;;;; Pure zero-`mut` cryptographic primitives module (`std.crypto`).
;;;;
;;;; Exposes pure `#![no_std]` zero-dependency digests, MACs, key derivation,
;;;; strict RFC 8032 Ed25519 signature verification, constant-time equality,
;;;; and zeroize-on-drop `Secret-Bytes` helpers. Lazily loaded when a script
;;;; references `std.crypto`.

std = module do
    @pub { crypto }
    crypto = module do
        @pub {
            c-sha256 as sha256,
            c-sha256-hex as sha256-hex,
            c-hmac-sha256 as hmac-sha256,
            c-hmac-sha256-secret as hmac-sha256-secret,
            c-sha512 as sha512,
            c-sha512-hex as sha512-hex,
            c-hmac-sha512 as hmac-sha512,
            c-hmac-sha512-secret as hmac-sha512-secret,
            c-blake2b as blake2b,
            c-blake2b-hex as blake2b-hex,
            c-blake2b-keyed as blake2b-keyed,
            c-blake2b-keyed-secret as blake2b-keyed-secret,
            c-blake3 as blake3,
            c-blake3-hex as blake3-hex,
            c-blake3-keyed as blake3-keyed,
            c-blake3-keyed-secret as blake3-keyed-secret,
            c-blake3-derive-key as blake3-derive-key,
            c-blake3-derive-key-secret as blake3-derive-key-secret,
            c-ed25519-verify as ed25519-verify,
            c-ct-eq as ct-eq,
            c-secret-ct-eq as secret-ct-eq,
            c-secret-from-bytes as secret-from-bytes,
            c-secret-from-str as secret-from-str,
            c-secret-expose as secret-expose,
            c-secret-len as secret-len,
        }

        ;;; Computes the 32-byte FIPS 180-4 SHA-256 digest of `data`.
        c-sha256 :: Bytes -> Bytes
        c-sha256 = data -> sha256-bytes data

        ;;; Computes the 64-character lowercase hex FIPS 180-4 SHA-256 digest of `data`.
        c-sha256-hex :: Bytes -> String
        c-sha256-hex = data -> sha256-hex data

        ;;; Computes the 32-byte RFC 2104 HMAC-SHA256 tag of `data` under `key`.
        c-hmac-sha256 :: Bytes -> Bytes -> Bytes
        c-hmac-sha256 = key data -> hmac-sha256 key data

        ;;; Computes the 32-byte RFC 2104 HMAC-SHA256 tag of `data` under a
        ;;; zeroize-on-drop `Secret-Bytes` `key`.
        c-hmac-sha256-secret :: Secret-Bytes -> Bytes -> Bytes
        c-hmac-sha256-secret = key data -> hmac-sha256-secret key data

        ;;; Computes the 64-byte FIPS 180-4 SHA-512 digest of `data`.
        c-sha512 :: Bytes -> Bytes
        c-sha512 = data -> sha512-bytes data

        ;;; Computes the 128-character lowercase hex FIPS 180-4 SHA-512 digest of `data`.
        c-sha512-hex :: Bytes -> String
        c-sha512-hex = data -> sha512-hex data

        ;;; Computes the 64-byte RFC 2104 HMAC-SHA512 tag of `data` under `key`.
        c-hmac-sha512 :: Bytes -> Bytes -> Bytes
        c-hmac-sha512 = key data -> hmac-sha512 key data

        ;;; Computes the 64-byte RFC 2104 HMAC-SHA512 tag of `data` under a
        ;;; zeroize-on-drop `Secret-Bytes` `key`.
        c-hmac-sha512-secret :: Secret-Bytes -> Bytes -> Bytes
        c-hmac-sha512-secret = key data -> hmac-sha512-secret key data

        ;;; Computes an unkeyed RFC 7693 BLAKE2b digest of `out-len` bytes (`1..=64`).
        c-blake2b :: Int -> Bytes -> Result[Bytes, String]
        c-blake2b = out-len data -> blake2b-bytes out-len data

        ;;; Computes an unkeyed RFC 7693 BLAKE2b lowercase hex digest of `out-len` bytes (`1..=64`).
        c-blake2b-hex :: Int -> Bytes -> Result[String, String]
        c-blake2b-hex = out-len data -> blake2b-hex out-len data

        ;;; Computes a keyed RFC 7693 BLAKE2b MAC of `out-len` bytes (`1..=64`) under `key` (`0..=64` bytes).
        c-blake2b-keyed :: Int -> Bytes -> Bytes -> Result[Bytes, String]
        c-blake2b-keyed = out-len key data -> blake2b-keyed out-len key data

        ;;; Computes a keyed RFC 7693 BLAKE2b MAC of `out-len` bytes (`1..=64`)
        ;;; under a zeroize-on-drop `Secret-Bytes` `key` (`0..=64` bytes).
        c-blake2b-keyed-secret :: Int -> Secret-Bytes -> Bytes -> Result[Bytes, String]
        c-blake2b-keyed-secret = out-len key data -> blake2b-keyed-secret out-len key data

        ;;; Computes the 32-byte BLAKE3 digest of `data`.
        c-blake3 :: Bytes -> Bytes
        c-blake3 = data -> blake3-bytes data

        ;;; Computes the 64-character lowercase hex BLAKE3 digest of `data`.
        c-blake3-hex :: Bytes -> String
        c-blake3-hex = data -> blake3-hex data

        ;;; Computes the 32-byte BLAKE3 keyed MAC of `data` under a 32-byte `key`.
        c-blake3-keyed :: Bytes -> Bytes -> Result[Bytes, String]
        c-blake3-keyed = key data -> blake3-keyed key data

        ;;; Computes the 32-byte BLAKE3 keyed MAC of `data` under a 32-byte
        ;;; zeroize-on-drop `Secret-Bytes` `key`.
        c-blake3-keyed-secret :: Secret-Bytes -> Bytes -> Result[Bytes, String]
        c-blake3-keyed-secret = key data -> blake3-keyed-secret key data

        ;;; Derives a 32-byte key from `material` using BLAKE3 with domain-separation `context`.
        c-blake3-derive-key :: String -> Bytes -> Bytes
        c-blake3-derive-key = context material -> blake3-derive-key context material

        ;;; Derives a 32-byte zeroize-on-drop `Secret-Bytes` key from `material`
        ;;; using BLAKE3 with a non-empty domain-separation `context`.
        c-blake3-derive-key-secret :: String -> Secret-Bytes -> Result[Secret-Bytes, String]
        c-blake3-derive-key-secret = context material -> blake3-derive-key-secret context material

        ;;; Verifies a strict RFC 8032 Ed25519 signature (`pubkey`, `sig`, `msg`).
        c-ed25519-verify :: Bytes -> Bytes -> Bytes -> Bool
        c-ed25519-verify = pubkey sig msg -> ed25519-verify pubkey sig msg

        ;;; Constant-time equality over two `Bytes` buffers.
        c-ct-eq :: Bytes -> Bytes -> Bool
        c-ct-eq = a b -> bytes-ct-eq a b

        ;;; Constant-time equality over two zeroize-on-drop `Secret-Bytes` buffers.
        c-secret-ct-eq :: Secret-Bytes -> Secret-Bytes -> Bool
        c-secret-ct-eq = a b -> secret-ct-eq a b

        ;;; Wraps `Bytes` into a zeroize-on-drop `Secret-Bytes`.
        c-secret-from-bytes :: Bytes -> Secret-Bytes
        c-secret-from-bytes = buf -> secret-from-bytes buf

        ;;; Wraps UTF-8 bytes of a `String` into a zeroize-on-drop `Secret-Bytes`.
        c-secret-from-str :: String -> Secret-Bytes
        c-secret-from-str = s -> secret-from-str s

        ;;; Copies raw bytes out of a `Secret-Bytes` into plain `Bytes`.
        c-secret-expose :: Secret-Bytes -> Bytes
        c-secret-expose = secret -> secret-expose secret

        ;;; Returns the byte length of a `Secret-Bytes` buffer.
        c-secret-len :: Secret-Bytes -> Int
        c-secret-len = secret -> secret-len secret
    end
end
