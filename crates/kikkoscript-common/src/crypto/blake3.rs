//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` implementation of
//! the official BLAKE3 cryptographic hash function, supporting standard
//! streaming hashing over arbitrarily large multi-chunk inputs, 32-byte keyed
//! hashing, and domain-separated key derivation (`derive_key`).

use alloc::string::String;

use super::{encode_hex_lower, zeroize_bytes, zeroize_u32s};

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;
const KEYED_HASH: u32 = 1 << 4;
const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

#[inline(always)]
fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[inline(always)]
fn round(state: &mut [u32; 16], m: &[u32; 16]) {
    // Columns
    g(state, 0, 4, 8, 12, m[0], m[1]);
    g(state, 1, 5, 9, 13, m[2], m[3]);
    g(state, 2, 6, 10, 14, m[4], m[5]);
    g(state, 3, 7, 11, 15, m[6], m[7]);
    // Diagonals
    g(state, 0, 5, 10, 15, m[8], m[9]);
    g(state, 1, 6, 11, 12, m[10], m[11]);
    g(state, 2, 7, 8, 13, m[12], m[13]);
    g(state, 3, 4, 9, 14, m[14], m[15]);
}

#[inline(always)]
fn permute(m: &mut [u32; 16]) {
    let mut permuted = [0u32; 16];
    for i in 0..16 {
        permuted[i] = m[MSG_PERMUTATION[i]];
    }
    *m = permuted;
}

fn compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut block = *block_words;
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);
    permute(&mut block);
    round(&mut state, &block);

    for i in 0..8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= chaining_value[i];
    }
    zeroize_u32s(&mut block);
    state
}

#[inline]
fn first_8_words(out: [u32; 16]) -> [u32; 8] {
    [
        out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
    ]
}

#[inline]
fn words_from_le_bytes_64(bytes: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    for i in 0..16 {
        words[i] = u32::from_le_bytes([
            bytes[i * 4],
            bytes[i * 4 + 1],
            bytes[i * 4 + 2],
            bytes[i * 4 + 3],
        ]);
    }
    words
}

#[inline]
fn words_from_le_bytes_32(bytes: &[u8; 32]) -> [u32; 8] {
    let mut words = [0u32; 8];
    for i in 0..8 {
        words[i] = u32::from_le_bytes([
            bytes[i * 4],
            bytes[i * 4 + 1],
            bytes[i * 4 + 2],
            bytes[i * 4 + 3],
        ]);
    }
    words
}

struct Output {
    input_chaining_value: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl Drop for Output {
    fn drop(&mut self) {
        zeroize_u32s(&mut self.input_chaining_value);
        zeroize_u32s(&mut self.block_words);
        self.counter = 0;
        self.block_len = 0;
        self.flags = 0;
    }
}

impl Output {
    fn chaining_value(&self) -> [u32; 8] {
        let mut out = compress(
            &self.input_chaining_value,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        );
        let cv = first_8_words(out);
        zeroize_u32s(&mut out);
        cv
    }

    fn root_output_bytes(&self, out_slice: &mut [u8]) {
        for (output_block_counter, out_block) in out_slice.chunks_mut(2 * 32).enumerate() {
            let mut words = compress(
                &self.input_chaining_value,
                &self.block_words,
                output_block_counter as u64,
                self.block_len,
                self.flags | ROOT,
            );
            for (word, out_word) in words.iter().zip(out_block.chunks_mut(4)) {
                out_word.copy_from_slice(&word.to_le_bytes()[..out_word.len()]);
            }
            zeroize_u32s(&mut words);
        }
    }
}

#[derive(Clone)]
struct ChunkState {
    chaining_value: [u32; 8],
    chunk_counter: u64,
    block: [u8; BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    flags: u32,
}

impl Drop for ChunkState {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.block);
        zeroize_u32s(&mut self.chaining_value);
        self.chunk_counter = 0;
        self.block_len = 0;
        self.blocks_compressed = 0;
        self.flags = 0;
    }
}

impl ChunkState {
    fn new(key_words: [u32; 8], chunk_counter: u64, flags: u32) -> Self {
        ChunkState {
            chaining_value: key_words,
            chunk_counter,
            block: [0u8; BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            flags,
        }
    }

    fn len(&self) -> usize {
        BLOCK_LEN * (self.blocks_compressed as usize) + (self.block_len as usize)
    }

    fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            CHUNK_START
        } else {
            0
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.block_len as usize == BLOCK_LEN {
                let mut block_words = words_from_le_bytes_64(&self.block);
                let mut out = compress(
                    &self.chaining_value,
                    &block_words,
                    self.chunk_counter,
                    BLOCK_LEN as u32,
                    self.flags | self.start_flag(),
                );
                self.chaining_value = first_8_words(out);
                zeroize_u32s(&mut out);
                zeroize_u32s(&mut block_words);
                self.blocks_compressed += 1;
                zeroize_bytes(&mut self.block);
                self.block_len = 0;
            }
            let want = BLOCK_LEN - (self.block_len as usize);
            let take = want.min(input.len());
            self.block[self.block_len as usize..self.block_len as usize + take]
                .copy_from_slice(&input[..take]);
            self.block_len += take as u8;
            input = &input[take..];
        }
    }

    fn output(&self) -> Output {
        let block_words = words_from_le_bytes_64(&self.block);
        Output {
            input_chaining_value: self.chaining_value,
            block_words,
            counter: self.chunk_counter,
            block_len: self.block_len as u32,
            flags: self.flags | self.start_flag() | CHUNK_END,
        }
    }
}

fn parent_output(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> Output {
    let mut block_words = [0u32; 16];
    block_words[0..8].copy_from_slice(&left_child_cv);
    block_words[8..16].copy_from_slice(&right_child_cv);
    Output {
        input_chaining_value: key_words,
        block_words,
        counter: 0,
        block_len: BLOCK_LEN as u32,
        flags: PARENT | flags,
    }
}

fn parent_cv(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: [u32; 8],
    flags: u32,
) -> [u32; 8] {
    parent_output(left_child_cv, right_child_cv, key_words, flags).chaining_value()
}

/// Streaming BLAKE3 hasher supporting standard hashing, 32-byte keyed MACs,
/// and domain-separated key derivation.
#[derive(Clone)]
pub struct Blake3 {
    chunk_state: ChunkState,
    key_words: [u32; 8],
    cv_stack: [[u32; 8]; 54],
    cv_stack_len: u8,
    flags: u32,
}

impl core::fmt::Debug for Blake3 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Blake3").finish_non_exhaustive()
    }
}

impl Default for Blake3 {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Blake3 {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.chunk_state.block);
        zeroize_u32s(&mut self.chunk_state.chaining_value);
        zeroize_u32s(&mut self.key_words);
        for cv in self.cv_stack.iter_mut() {
            zeroize_u32s(cv);
        }
        self.cv_stack_len = 0;
    }
}

impl Blake3 {
    fn new_internal(key_words: [u32; 8], flags: u32) -> Self {
        Blake3 {
            chunk_state: ChunkState::new(key_words, 0, flags),
            key_words,
            cv_stack: [[0u32; 8]; 54],
            cv_stack_len: 0,
            flags,
        }
    }

    /// Creates a standard unkeyed BLAKE3 hasher.
    pub fn new() -> Self {
        Self::new_internal(IV, 0)
    }

    /// Creates a BLAKE3 keyed-hash (MAC) hasher with a 32-byte key.
    pub fn new_keyed(key: &[u8; 32]) -> Self {
        let mut key_words = words_from_le_bytes_32(key);
        let hasher = Self::new_internal(key_words, KEYED_HASH);
        zeroize_u32s(&mut key_words);
        hasher
    }

    /// Creates a BLAKE3 key-derivation hasher for the given domain-separation
    /// `context` string.
    pub fn new_derive_key(context: &str) -> Self {
        let mut context_hasher = Self::new_internal(IV, DERIVE_KEY_CONTEXT);
        context_hasher.update(context.as_bytes());
        let mut context_key = context_hasher.finalize_bytes();
        let mut context_key_words = words_from_le_bytes_32(&context_key);
        zeroize_bytes(&mut context_key);
        let hasher = Self::new_internal(context_key_words, DERIVE_KEY_MATERIAL);
        zeroize_u32s(&mut context_key_words);
        hasher
    }

    fn push_stack(&mut self, cv: [u32; 8]) {
        self.cv_stack[self.cv_stack_len as usize] = cv;
        self.cv_stack_len += 1;
    }

    fn pop_stack(&mut self) -> [u32; 8] {
        self.cv_stack_len -= 1;
        let cv = self.cv_stack[self.cv_stack_len as usize];
        zeroize_u32s(&mut self.cv_stack[self.cv_stack_len as usize]);
        cv
    }

    fn add_chunk_chaining_value(&mut self, mut chunk_cv: [u32; 8], mut total_chunks: u64) {
        while total_chunks & 1 == 0 {
            let mut left_cv = self.pop_stack();
            let parent = parent_cv(left_cv, chunk_cv, self.key_words, self.flags);
            zeroize_u32s(&mut left_cv);
            zeroize_u32s(&mut chunk_cv);
            chunk_cv = parent;
            total_chunks >>= 1;
        }
        self.push_stack(chunk_cv);
        zeroize_u32s(&mut chunk_cv);
    }

    /// Feeds raw bytes into the BLAKE3 hasher.
    pub fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.chunk_state.len() == CHUNK_LEN {
                let mut chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                zeroize_u32s(&mut chunk_cv);
                self.chunk_state = ChunkState::new(self.key_words, total_chunks, self.flags);
            }
            let want = CHUNK_LEN - self.chunk_state.len();
            let take = want.min(input.len());
            self.chunk_state.update(&input[..take]);
            input = &input[take..];
        }
    }

    /// Finalizes the BLAKE3 digest into a 32-byte array.
    pub fn finalize_bytes(&self) -> [u8; 32] {
        let mut output = self.chunk_state.output();
        let mut parent_nodes_remaining = self.cv_stack_len as usize;
        while parent_nodes_remaining > 0 {
            parent_nodes_remaining -= 1;
            let mut right_cv = output.chaining_value();
            output = parent_output(
                self.cv_stack[parent_nodes_remaining],
                right_cv,
                self.key_words,
                self.flags,
            );
            zeroize_u32s(&mut right_cv);
        }
        let mut out = [0u8; 32];
        output.root_output_bytes(&mut out);
        out
    }

    /// Finalizes the BLAKE3 digest into a 64-character lowercase hex string.
    pub fn finalize_hex(&self) -> String {
        encode_hex_lower(&self.finalize_bytes())
    }
}

/// Computes the 32-byte BLAKE3 hash of `data`.
pub fn blake3_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = Blake3::new();
    h.update(data);
    h.finalize_bytes()
}

/// Computes the 64-character lowercase hex BLAKE3 hash of `data`.
pub fn blake3_hex(data: &[u8]) -> String {
    let mut h = Blake3::new();
    h.update(data);
    h.finalize_hex()
}

/// Computes the 32-byte keyed BLAKE3 MAC of `data` under `key`.
pub fn blake3_keyed(key: &[u8; 32], data: &[u8]) -> [u8; 32] {
    let mut h = Blake3::new_keyed(key);
    h.update(data);
    h.finalize_bytes()
}

/// Derives a 32-byte key from `context` and `key_material` using BLAKE3
/// key-derivation mode.
pub fn blake3_derive_key(context: &str, key_material: &[u8]) -> [u8; 32] {
    let mut h = Blake3::new_derive_key(context);
    h.update(key_material);
    h.finalize_bytes()
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::*;

    fn test_input(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i % 251) as u8).collect()
    }

    #[test]
    fn official_blake3_test_vectors() {
        let cases: &[(usize, &str)] = &[
            (0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
            (1, "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
            (63, "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b"),
            (64, "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
            (65, "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"),
            (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
            (1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
            (2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
            (3072, "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"),
        ];
        for &(len, expected) in cases {
            let inp = test_input(len);
            assert_eq!(blake3_hex(&inp), expected, "blake3 mismatch at len={}", len);
            // Multi-chunk streaming produces identical digest.
            let mut st = Blake3::new();
            for chunk in inp.chunks(37) {
                st.update(chunk);
            }
            assert_eq!(st.finalize_hex(), expected, "streaming mismatch at len={}", len);
        }

        // Official keyed_hash and derive_key vectors
        let key: &[u8; 32] = b"whats the Elvish word for friend";
        assert_eq!(
            encode_hex_lower(&blake3_keyed(key, b"")),
            "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26"
        );
        assert_eq!(
            encode_hex_lower(&blake3_keyed(key, &test_input(1025))),
            "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69"
        );

        let ctx = "BLAKE3 2019-12-27 16:29:52 test vectors context";
        assert_eq!(
            encode_hex_lower(&blake3_derive_key(ctx, b"")),
            "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"
        );
        assert_eq!(
            encode_hex_lower(&blake3_derive_key(ctx, &test_input(1025))),
            "effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb"
        );
    }
}
