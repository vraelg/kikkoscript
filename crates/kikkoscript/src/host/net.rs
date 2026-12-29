use std::io;

use crate::{
    common::{Data, Inject, Ty, EffectType},
    compat::*,
    kernel::{TcpClose, TcpOpen, TcpTryRead, TcpWrite},
};

use super::Host;

impl<'a> Host<'a> {
    /// Explicitly forbids all TCP network effects (`Tcp-Open`, `Tcp-Write`,
    /// `Tcp-Try-Read`, `Tcp-Close`), failing closed even if another builder
    /// previously enabled TCP access.
    pub fn forbid_net(self) -> Self {
        use crate::common::effect as eff_ids;
        self.on_builtin_effect::<TcpOpen, Result<crate::common::UserDataHandle, String>, _>(
            eff_ids::TCP_OPEN_EFFECT_ID,
            |_| Err("Network access (Tcp-Open) is explicitly forbidden by host policy".to_string()),
        )
        .on_builtin_effect::<TcpWrite, Result<i64, String>, _>(
            eff_ids::TCP_WRITE_EFFECT_ID,
            |_| Err("Network access (Tcp-Write) is explicitly forbidden by host policy".to_string()),
        )
        .on_builtin_effect::<TcpTryRead, Data, _>(
            eff_ids::TCP_TRY_READ_EFFECT_ID,
            |_| {
                Err(
                    "Network access (Tcp-Try-Read) is explicitly forbidden by host policy"
                        .to_string(),
                )
            },
        )
        .on_builtin_effect::<TcpClose, (), _>(eff_ids::TCP_CLOSE_EFFECT_ID, |_| {
            Err("Network access (Tcp-Close) is explicitly forbidden by host policy".to_string())
        })
    }

    /// Grants capability-gated non-blocking TCP socket effects (`Tcp-Open`,
    /// `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`) restricted strictly to hosts
    /// in `allowed_hosts` (e.g. `["127.0.0.1", "localhost"]`).
    ///
    /// Each open socket is wrapped in an opaque [`UserDataHandle`] owned by the
    /// guest fiber rather than stored in a `Host`-scoped table. Dropping the
    /// fiber (including on `Budget` exhaustion when untrusted `defer` blocks
    /// are skipped) immediately closes the OS `TcpStream` via Rust RAII and
    /// releases its slot toward the concurrent socket cap.
    ///
    /// Sockets are opened with `set_nonblocking(true)` so `Tcp-Try-Read`
    /// returns `Tcp-Would-Block ()` immediately without blocking the fiber,
    /// enabling cooperative multiplexing inside `std.concurrency.scope` with
    /// zero `unsafe` code and zero external dependencies.
    ///
    /// # Cross-Process Replay Disclaimer
    ///
    /// `Tcp-Open` returns a process-local [`UserDataHandle`]. In-process
    /// record/replay via [`Host::eval_source_recorded`] + [`Host::replay_source`]
    /// works cleanly, but traces holding raw `UserDataHandle` socket objects
    /// cannot be serialized across separate OS processes.
    pub fn with_tcp_allowlist<I, S>(self, allowed_hosts: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.with_tcp_policy(
            allowed_hosts
                .into_iter()
                .map(|h| (h.into().trim().to_ascii_lowercase(), None))
                .collect(),
        )
    }

    /// Like [`Host::with_tcp_allowlist`], restricting outbound TCP connections
    /// to explicit `(host, port)` allowlist pairs.
    pub fn with_tcp_host_port_allowlist<I, S>(self, allowed_endpoints: I) -> Self
    where
        I: IntoIterator<Item = (S, u16)>,
        S: Into<String>,
    {
        self.with_tcp_policy(
            allowed_endpoints
                .into_iter()
                .map(|(h, p)| (h.into().trim().to_ascii_lowercase(), Some(p)))
                .collect(),
        )
    }

    fn with_tcp_policy(self, allowed_rules: Vec<(String, Option<u16>)>) -> Self {
        use crate::common::UserDataHandle;
        use std::{
            io::{Read, Write},
            net::{TcpStream, ToSocketAddrs},
            sync::{
                atomic::{AtomicBool, AtomicUsize, Ordering},
                mpsc, Mutex,
            },
            time::Duration,
        };

        const MAX_SOCKETS: usize = 64;
        const MAX_IN_FLIGHT_DNS: usize = 16;
        const DNS_TIMEOUT: Duration = Duration::from_secs(2);
        const CONNECT_TIMEOUT: Duration = Duration::from_millis(500);
        const MAX_READ_CHUNK: usize = 65_536;

        struct DnsSlotGuard {
            in_flight: Arc<AtomicUsize>,
        }

        impl DnsSlotGuard {
            fn try_acquire(in_flight: &Arc<AtomicUsize>) -> Option<Self> {
                let mut cur = in_flight.load(Ordering::Acquire);
                loop {
                    if cur >= MAX_IN_FLIGHT_DNS {
                        return None;
                    }
                    match in_flight.compare_exchange_weak(
                        cur,
                        cur + 1,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            return Some(DnsSlotGuard {
                                in_flight: Arc::clone(in_flight),
                            });
                        }
                        Err(actual) => cur = actual,
                    }
                }
            }
        }

        impl Drop for DnsSlotGuard {
            fn drop(&mut self) {
                self.in_flight.fetch_sub(1, Ordering::AcqRel);
            }
        }

        struct ManagedTcpSocket {
            stream: Mutex<Option<TcpStream>>,
            active_sockets: Arc<AtomicUsize>,
            slot_held: AtomicBool,
        }

        impl ManagedTcpSocket {
            fn close_now(&self) {
                {
                    let mut guard = self.stream.lock().unwrap_or_else(|e| e.into_inner());
                    let _ = guard.take();
                }
                if self.slot_held.swap(false, Ordering::AcqRel) {
                    self.active_sockets.fetch_sub(1, Ordering::AcqRel);
                }
            }
        }

        impl Drop for ManagedTcpSocket {
            fn drop(&mut self) {
                self.close_now();
            }
        }

        struct SlotReservation {
            active_sockets: Arc<AtomicUsize>,
            armed: bool,
        }

        impl SlotReservation {
            fn try_acquire(active_sockets: &Arc<AtomicUsize>) -> Option<Self> {
                let mut cur = active_sockets.load(Ordering::Acquire);
                loop {
                    if cur >= MAX_SOCKETS {
                        return None;
                    }
                    match active_sockets.compare_exchange_weak(
                        cur,
                        cur + 1,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            return Some(SlotReservation {
                                active_sockets: Arc::clone(active_sockets),
                                armed: true,
                            });
                        }
                        Err(actual) => cur = actual,
                    }
                }
            }

            fn into_socket(mut self, stream: TcpStream) -> ManagedTcpSocket {
                self.armed = false;
                ManagedTcpSocket {
                    stream: Mutex::new(Some(stream)),
                    active_sockets: Arc::clone(&self.active_sockets),
                    slot_held: AtomicBool::new(true),
                }
            }
        }

        impl Drop for SlotReservation {
            fn drop(&mut self) {
                if self.armed {
                    self.active_sockets.fetch_sub(1, Ordering::AcqRel);
                }
            }
        }

        let rules: Arc<Vec<(String, Option<u16>)>> = Arc::new(allowed_rules);
        let active_sockets: Arc<AtomicUsize> = Arc::new(AtomicUsize::new(0));
        let in_flight_dns: Arc<AtomicUsize> = Arc::new(AtomicUsize::new(0));

        let allow_open = Arc::clone(&rules);
        let active_open = Arc::clone(&active_sockets);
        let dns_open = Arc::clone(&in_flight_dns);

        use crate::common::effect as eff_ids;
        let mut host = self
            .on_builtin_effect::<TcpOpen, Result<UserDataHandle, String>, _>(
            eff_ids::TCP_OPEN_EFFECT_ID,
            move |TcpOpen { host, port }| {
                if !(1..=65535).contains(&port) {
                    return Ok(Err(format!("Invalid TCP port {}", port)));
                }
                let port_u16 = port as u16;
                let norm = host.trim().to_ascii_lowercase();
                let permitted = allow_open.iter().any(|(h, p_opt)| {
                    *h == norm && p_opt.is_none_or(|allowed_p| allowed_p == port_u16)
                });
                if !permitted {
                    return Ok(Err(format!(
                        "TCP access denied: '{}:{}' is not in allowlist",
                        host, port
                    )));
                }
                // Reserve a concurrent-socket slot atomically before DNS/connect
                // so no mutex is held across blocking network I/O and failed
                // connects release their slot automatically via RAII.
                let Some(slot) = SlotReservation::try_acquire(&active_open) else {
                    return Ok(Err(format!(
                        "TCP socket limit ({}) exceeded",
                        MAX_SOCKETS
                    )));
                };
                // Reserve an in-flight DNS resolver thread slot whose guard moves
                // INTO the worker thread so timed-out lookups cannot leak
                // unbounded OS threads past `MAX_IN_FLIGHT_DNS`.
                let Some(dns_guard) = DnsSlotGuard::try_acquire(&dns_open) else {
                    return Ok(Err(format!(
                        "Too many concurrent DNS lookups in flight (limit {})",
                        MAX_IN_FLIGHT_DNS
                    )));
                };
                // Resolve DNS with a strict wall-clock timeout so a stalled
                // resolver cannot hang the host indefinitely.
                let norm_for_dns = norm.clone();
                let (dns_tx, dns_rx) = mpsc::channel();
                if let Err(err) = std::thread::Builder::new()
                    .name("kk-tcp-dns".to_string())
                    .spawn(move || {
                        let _guard = dns_guard;
                        let res = (norm_for_dns.as_str(), port_u16)
                            .to_socket_addrs()
                            .map(|it| it.collect::<Vec<std::net::SocketAddr>>());
                        let _ = dns_tx.send(res);
                    })
                {
                    return Ok(Err(format!(
                        "Unable to spawn DNS lookup worker for '{}:{}': {}",
                        host, port, err
                    )));
                }
                let addrs: Vec<std::net::SocketAddr> = match dns_rx.recv_timeout(DNS_TIMEOUT) {
                    Ok(Ok(v)) => v,
                    Ok(Err(_)) => return Ok(Err(format!("Could not resolve '{}:{}'", host, port))),
                    Err(_) => {
                        return Ok(Err(format!(
                            "DNS resolution timed out for '{}:{}'",
                            host, port
                        )))
                    }
                };
                if addrs.is_empty() {
                    return Ok(Err(format!("Could not resolve '{}:{}'", host, port)));
                }
                for candidate in &addrs {
                    if !tcp_resolved_ip_permitted(&norm, candidate.ip()) {
                        return Ok(Err(format!(
                            "TCP access denied: host '{}' resolved to restricted non-global IP '{}'",
                            host,
                            candidate.ip()
                        )));
                    }
                }
                let stream = match connect_any_with_deadline(&addrs, CONNECT_TIMEOUT) {
                    Ok(s) => s,
                    Err(err) => return Ok(Err(err)),
                };
                if let Err(err) = stream.set_nonblocking(true) {
                    return Ok(Err(format!("Failed to set non-blocking mode: {}", err)));
                }
                let handle = UserDataHandle::new(slot.into_socket(stream));
                Ok(Ok(handle))
            },
        )
        .on_builtin_effect::<TcpWrite, Result<i64, String>, _>(
            eff_ids::TCP_WRITE_EFFECT_ID,
            move |TcpWrite { handle, data }| {
                let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() else {
                    return Ok(Err(String::from("Invalid TCP handle")));
                };
                let mut guard = sock.stream.lock().unwrap_or_else(|e| e.into_inner());
                let Some(stream) = guard.as_mut() else {
                    return Ok(Err(String::from("TCP handle is already closed")));
                };
                match stream.write(data.as_slice()) {
                    Ok(n) => Ok(Ok(n as i64)),
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => Ok(Ok(0)),
                    Err(err) => Ok(Err(format!("TCP write error: {}", err))),
                }
            },
        )
        .on_builtin_effect::<TcpTryRead, Data, _>(
            eff_ids::TCP_TRY_READ_EFFECT_ID,
            move |TcpTryRead { handle, max_bytes }| {
                let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() else {
                    return Ok(Data::label(
                        "Tcp-Err",
                        Data::string(String::from("Invalid TCP handle")),
                    ));
                };
                if max_bytes <= 0 {
                    return Ok(Data::label(
                        "Tcp-Err",
                        Data::string(format!(
                            "Tcp-Try-Read max-bytes must be positive, got {}",
                            max_bytes
                        )),
                    ));
                }
                let mut guard = sock.stream.lock().unwrap_or_else(|e| e.into_inner());
                let Some(stream) = guard.as_mut() else {
                    return Ok(Data::label(
                        "Tcp-Err",
                        Data::string(String::from("TCP handle is already closed")),
                    ));
                };
                let cap = (max_bytes.min(MAX_READ_CHUNK as i64)) as usize;
                let mut buf = vec![0u8; cap];
                match stream.read(&mut buf) {
                    Ok(0) => Ok(Data::label("Tcp-Eof", Data::Unit)),
                    Ok(n) => {
                        buf.truncate(n);
                        if buf.capacity() > n.saturating_mul(2) {
                            buf.shrink_to_fit();
                        }
                        Ok(Data::label(
                            "Tcp-Data",
                            Data::Bytes(crate::common::KkBytes::new(buf)),
                        ))
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                        Ok(Data::label("Tcp-Would-Block", Data::Unit))
                    }
                    Err(err) => Ok(Data::label(
                        "Tcp-Err",
                        Data::string(format!("TCP read error: {}", err)),
                    )),
                }
            },
        )
        .on_builtin_effect::<TcpClose, (), _>(
            eff_ids::TCP_CLOSE_EFFECT_ID,
            move |TcpClose(handle)| {
                if let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() {
                    sock.close_now();
                }
                Ok(())
            },
        );
        host.effect_sigs.insert(
            String::from(TcpTryRead::NAME),
            (TcpTryRead::ty(), Ty::Named(String::from("Tcp-Read"), Vec::new())),
        );
        host
    }

}

/// Returns `true` when `ip` belongs to a loopback, private, link-local (cloud
/// metadata), CGNAT, unspecified, multicast, broadcast, documentation,
/// benchmarking, reserved, or IPv4-mapped non-global range.
fn is_non_global_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => {
            let o = v4.octets();
            v4.is_private()
                || v4.is_loopback()
                || v4.is_link_local()
                || v4.is_broadcast()
                || v4.is_documentation()
                || v4.is_unspecified()
                || v4.is_multicast()
                || o[0] == 0
                || (o[0] == 100 && (o[1] & 0xc0) == 64)
                || (o[0] == 192 && o[1] == 0 && o[2] == 0)
                || (o[0] == 198 && (o[1] == 18 || o[1] == 19))
                || o[0] >= 240
        }
        std::net::IpAddr::V6(v6) => {
            if let Some(v4) = v6.to_ipv4_mapped() {
                return is_non_global_ip(std::net::IpAddr::V4(v4));
            }
            let seg = v6.segments();
            // Deprecated IPv4-compatible `::a.b.c.d`, SIIT `::ffff:0:a.b.c.d`,
            // NAT64 (`64:ff9b::/96` & `64:ff9b:1::/48`), 6to4 (`2002::/16`),
            // Teredo (`2001::/32`), Discard-Only (`100::/64`), and Benchmarking (`2001:2::/48`).
            if seg[0..6] == [0; 6]
                || (seg[0..4] == [0; 4] && seg[4] == 0xffff && seg[5] == 0)
                || (seg[0] == 0x0064 && seg[1] == 0xff9b)
                || seg[0] == 0x2002
                || (seg[0] == 0x2001 && seg[1] == 0x0000)
                || (seg[0] == 0x0100 && seg[1] == 0 && seg[2] == 0 && seg[3] == 0)
                || (seg[0] == 0x2001 && seg[1] == 0x0002 && seg[2] == 0)
            {
                return true;
            }
            v6.is_loopback()
                || v6.is_unspecified()
                || v6.is_multicast()
                || (seg[0] & 0xfe00) == 0xfc00
                || (seg[0] & 0xffc0) == 0xfe80
                || (seg[0] & 0xffc0) == 0xfec0
                || (seg[0] == 0x2001 && seg[1] == 0x0db8)
        }
    }
}


/// Maximum number of resolved `SocketAddr` candidates attempted by a single
/// `Tcp-Open` call under the shared overall connect deadline.
const MAX_CONNECT_ADDRS: usize = 16;

/// Attempts to connect sequentially to up to [`MAX_CONNECT_ADDRS`] resolved
/// candidate addresses under a single shared overall deadline, slicing each
/// attempt's timeout (`remaining / remaining_addrs.max(1)` with a 100 ms floor
/// capped by `remaining`) so a single silently-blackholed address cannot starve
/// subsequent fallback addresses.
fn connect_any_with_deadline(
    addrs: &[std::net::SocketAddr],
    overall_timeout: std::time::Duration,
) -> Result<std::net::TcpStream, String> {
    connect_any_with_deadline_using(addrs, overall_timeout, |addr, slice| {
        std::net::TcpStream::connect_timeout(addr, slice)
    })
}

fn connect_any_with_deadline_using<S, F>(
    addrs: &[std::net::SocketAddr],
    overall_timeout: std::time::Duration,
    mut connect_fn: F,
) -> Result<S, String>
where
    F: FnMut(&std::net::SocketAddr, std::time::Duration) -> io::Result<S>,
{
    use std::time::{Duration, Instant};

    const MIN_PER_ADDR_TIMEOUT: Duration = Duration::from_millis(100);

    let deadline = Instant::now() + overall_timeout;
    let limit = addrs.len().min(MAX_CONNECT_ADDRS);
    let mut attempted = 0usize;
    let mut last_err: Option<io::Error> = None;

    for (idx, addr) in addrs[..limit].iter().enumerate() {
        let now = Instant::now();
        let Some(remaining) = deadline.checked_duration_since(now) else {
            break;
        };
        if remaining.is_zero() {
            break;
        }
        let remaining_addrs = (limit - idx).max(1) as u32;
        let slice = (remaining / remaining_addrs)
            .max(MIN_PER_ADDR_TIMEOUT)
            .min(remaining);
        attempted += 1;
        match connect_fn(addr, slice) {
            Ok(stream) => return Ok(stream),
            Err(err) => last_err = Some(err),
        }
    }

    match last_err {
        Some(err) => Err(format!(
            "TCP connect failed after trying {} address(es): {}",
            attempted, err
        )),
        None => Err(format!(
            "TCP connect timed out after trying {} address(es)",
            attempted
        )),
    }
}

/// Validates that a resolved `SocketAddr` IP is permitted for `requested_host`:
/// literal IPs must match the allowlisted literal; `"localhost"` may resolve
/// only to loopback; domain names may resolve only to globally routable IPs
/// (blocking DNS-rebinding SSRF to loopback, RFC1918, and cloud metadata IPs).
pub(crate) fn tcp_resolved_ip_permitted(requested_host: &str, ip: std::net::IpAddr) -> bool {
    let bare = requested_host
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .unwrap_or(requested_host);
    if let Ok(lit) = bare.parse::<std::net::IpAddr>() {
        return lit == ip;
    }
    if bare == "localhost" {
        return ip.is_loopback();
    }
    !is_non_global_ip(ip)
}


#[cfg(test)]
mod tcp_ssrf_tests {
    use super::*;
    use std::net::IpAddr;

    #[test]
    fn tcp_resolved_ip_blocks_dns_rebinding_ssrf_and_permits_explicit_literals() {
        let parse = |s: &str| s.parse::<IpAddr>().unwrap();
        // Domain names must never connect to loopback, RFC1918, IMDS, CGNAT, ULA, or mapped IPv4.
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("169.254.169.254")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("10.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("172.16.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("192.168.1.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("100.64.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("0.0.0.0")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("fe80::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("fc00::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:169.254.169.254")));
        // MED-3: IPv6 tunnel / translation / discard / benchmark / SIIT prefixes blocked.
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2002:7f00:0001::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2001:0000::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("64:ff9b::7f00:1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("64:ff9b:1::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("100::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2001:2::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:0:127.0.0.1")));
        // Global IPs are permitted for allowlisted domains.
        assert!(tcp_resolved_ip_permitted("api.example", parse("93.184.216.34")));
        assert!(tcp_resolved_ip_permitted("api.example", parse("2606:2800:220:1::1")));
        // Explicit literal IPs and localhost are permitted only for their exact targets.
        assert!(tcp_resolved_ip_permitted("127.0.0.1", parse("127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("127.0.0.1", parse("169.254.169.254")));
        assert!(tcp_resolved_ip_permitted("localhost", parse("127.0.0.1")));
        assert!(tcp_resolved_ip_permitted("localhost", parse("::1")));
        assert!(!tcp_resolved_ip_permitted("localhost", parse("169.254.169.254")));
    }

    #[test]
    fn connect_any_with_deadline_falls_back_to_live_addr_and_caps_attempts() {
        use std::net::{SocketAddr, TcpListener};
        use std::time::Duration;

        // Use a non-ephemeral closed loopback port (outside OS ephemeral port
        // ranges so Linux TCP simultaneous-open self-connect and parallel test
        // port reuse are impossible).
        let closed_addr: SocketAddr = (1u16..=64)
            .map(|p| SocketAddr::from(([127, 0, 0, 1], p)))
            .find(|a| std::net::TcpStream::connect_timeout(a, Duration::from_millis(50)).is_err())
            .expect("find closed low loopback port");
        let live_listener = TcpListener::bind("127.0.0.1:0").expect("bind live loopback listener");
        let live_addr = live_listener.local_addr().unwrap();

        let accept_thread = std::thread::spawn(move || {
            let (_stream, _peer) = live_listener.accept().expect("accept fallback connection");
        });

        // Unreachable address first, live listener second -> connects cleanly via fallback.
        let stream = connect_any_with_deadline(&[closed_addr, live_addr], Duration::from_secs(2))
            .expect("multi-addr connect must fall back from closed address to live listener");
        assert_eq!(stream.peer_addr().unwrap(), live_addr);
        drop(stream);
        accept_thread.join().unwrap();

        // More than MAX_CONNECT_ADDRS unreachable addresses -> caps at 16 attempts.
        let many_closed = vec![closed_addr; MAX_CONNECT_ADDRS + 5];
        let err = connect_any_with_deadline(&many_closed, Duration::from_secs(2))
            .expect_err("all closed addresses must fail");
        assert!(
            err.contains("trying 16 address(es)"),
            "expected cap at 16 attempts, got: {}",
            err
        );
    }

    #[test]
    fn connect_any_with_deadline_slices_per_addr_timeout_without_starving_fallback() {
        use std::net::SocketAddr;
        use std::time::Duration;

        let blackhole_v6: SocketAddr = "[::1]:65001".parse().unwrap();
        let live_v4: SocketAddr = "127.0.0.1:65002".parse().unwrap();

        let mut observed_slices: Vec<(SocketAddr, Duration)> = Vec::new();
        let connected = connect_any_with_deadline_using(
            &[blackhole_v6, live_v4],
            Duration::from_millis(500),
            |addr, slice| {
                observed_slices.push((*addr, slice));
                if *addr == blackhole_v6 {
                    // Simulate a silently dropped SYN consuming the full per-address slice.
                    std::thread::sleep(slice);
                    Err(io::Error::new(io::ErrorKind::TimedOut, "simulated blackhole"))
                } else {
                    Ok(*addr)
                }
            },
        )
        .expect("fallback IPv4 must succeed after blackholed IPv6 slice expires");

        assert_eq!(connected, live_v4);
        assert_eq!(observed_slices.len(), 2);
        assert!(
            observed_slices[0].1 <= Duration::from_millis(260),
            "first of 2 addresses under 500 ms deadline must be sliced near 250 ms, got {:?}",
            observed_slices[0].1
        );
        assert!(
            observed_slices[0].1 >= Duration::from_millis(100),
            "per-address slice must honor 100 ms floor, got {:?}",
            observed_slices[0].1
        );

        // With 10 addresses under 500 ms, the 100 ms floor applies (500 / 10 = 50 -> 100 ms),
        // capped by remaining time so total attempts stop once the overall deadline expires.
        let many: Vec<SocketAddr> = (0..10)
            .map(|i| SocketAddr::from(([127, 0, 0, 1], 60_000 + i)))
            .collect();
        let mut many_slices: Vec<Duration> = Vec::new();
        let res: Result<(), String> = connect_any_with_deadline_using(
            &many,
            Duration::from_millis(260),
            |_addr, slice| {
                many_slices.push(slice);
                std::thread::sleep(slice);
                Err(io::Error::new(io::ErrorKind::TimedOut, "blackhole"))
            },
        );
        assert!(res.is_err());
        assert!(
            many_slices.len() >= 2 && many_slices.len() <= 4,
            "expected ~3 sliced attempts under 260 ms deadline with 100 ms floor, got {:?}",
            many_slices
        );
        assert!(
            many_slices[0] >= Duration::from_millis(95)
                && many_slices[0] <= Duration::from_millis(110),
            "10-addr slice under 260 ms must clamp to ~100 ms floor, got {:?}",
            many_slices[0]
        );
    }

    #[test]
    fn tcp_try_read_rejects_non_positive_max_bytes_with_tcp_err() {
        use std::net::TcpListener;

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback listener");
        let port = listener.local_addr().unwrap().port();
        let server = std::thread::spawn(move || {
            let (_sock, _) = listener.accept().expect("accept client");
            std::thread::sleep(std::time::Duration::from_millis(150));
        });

        let mut host = Host::sandbox(200_000).with_tcp_allowlist(["127.0.0.1"]);
        let (zero_err, neg_err): (bool, bool) = host
            .eval_str_as(&format!(
                r#"
use std.net.{{ tcp-open, tcp-try-read, tcp-close }}
conn = unwrap (tcp-open "127.0.0.1" {port})
defer do tcp-close conn end
r0 = match tcp-try-read conn 0 do
    | Tcp-Err msg -> str-contains "positive" msg
    | _ -> false
end
rn = match tcp-try-read conn -5 do
    | Tcp-Err msg -> str-contains "positive" msg
    | _ -> false
end
(r0, rn)
"#,
                port = port
            ))
            .expect("tcp-try-read non-positive max-bytes script should succeed");
        assert!(zero_err, "max-bytes = 0 must return Tcp-Err");
        assert!(neg_err, "max-bytes = -5 must return Tcp-Err");
        let _ = server.join();
    }
}
