#[inline]
pub(super) fn in_cp_ranges(cp: u32, table: &[(u32, u32)]) -> bool {
    table
        .binary_search_by(|&(lo, hi)| {
            if cp < lo {
                core::cmp::Ordering::Greater
            } else if cp > hi {
                core::cmp::Ordering::Less
            } else {
                core::cmp::Ordering::Equal
            }
        })
        .is_ok()
}

/// Unicode General Category `Nd` (Decimal_Number) ranges (UCD 15.1).
const UNICODE_ND_RANGES: &[(u32, u32)] = &[
    (0x0030, 0x0039),
    (0x0660, 0x0669),
    (0x06F0, 0x06F9),
    (0x07C0, 0x07C9),
    (0x0966, 0x096F),
    (0x09E6, 0x09EF),
    (0x0A66, 0x0A6F),
    (0x0AE6, 0x0AEF),
    (0x0B66, 0x0B6F),
    (0x0BE6, 0x0BEF),
    (0x0C66, 0x0C6F),
    (0x0CE6, 0x0CEF),
    (0x0D66, 0x0D6F),
    (0x0DE6, 0x0DEF),
    (0x0E50, 0x0E59),
    (0x0ED0, 0x0ED9),
    (0x0F20, 0x0F29),
    (0x1040, 0x1049),
    (0x1090, 0x1099),
    (0x17E0, 0x17E9),
    (0x1810, 0x1819),
    (0x1946, 0x194F),
    (0x19D0, 0x19D9),
    (0x1A80, 0x1A89),
    (0x1A90, 0x1A99),
    (0x1B50, 0x1B59),
    (0x1BB0, 0x1BB9),
    (0x1C40, 0x1C49),
    (0x1C50, 0x1C59),
    (0xA620, 0xA629),
    (0xA8D0, 0xA8D9),
    (0xA900, 0xA909),
    (0xA9D0, 0xA9D9),
    (0xA9F0, 0xA9F9),
    (0xAA50, 0xAA59),
    (0xABF0, 0xABF9),
    (0xFF10, 0xFF19),
    (0x104A0, 0x104A9),
    (0x10D30, 0x10D39),
    (0x11066, 0x1106F),
    (0x110F0, 0x110F9),
    (0x11136, 0x1113F),
    (0x111D0, 0x111D9),
    (0x112F0, 0x112F9),
    (0x11450, 0x11459),
    (0x114D0, 0x114D9),
    (0x11650, 0x11659),
    (0x116C0, 0x116C9),
    (0x11730, 0x11739),
    (0x118E0, 0x118E9),
    (0x11950, 0x11959),
    (0x11C50, 0x11C59),
    (0x11D50, 0x11D59),
    (0x11DA0, 0x11DA9),
    (0x11F50, 0x11F59),
    (0x16A60, 0x16A69),
    (0x16AC0, 0x16AC9),
    (0x16B50, 0x16B59),
    (0x1D7CE, 0x1D7FF),
    (0x1E140, 0x1E149),
    (0x1E2F0, 0x1E2F9),
    (0x1E4F0, 0x1E4F9),
    (0x1E950, 0x1E959),
    (0x1FBF0, 0x1FBF9),
];

/// Unicode General + CJK Punctuation ranges (`\p{P}` core blocks).
const UNICODE_PUNCT_RANGES: &[(u32, u32)] = &[
    (0x00A1, 0x00A1),
    (0x00A7, 0x00A7),
    (0x00AB, 0x00AB),
    (0x00B6, 0x00B7),
    (0x00BB, 0x00BB),
    (0x00BF, 0x00BF),
    (0x037E, 0x037E),
    (0x0387, 0x0387),
    (0x055A, 0x055F),
    (0x0589, 0x058A),
    (0x05BE, 0x05BE),
    (0x05C0, 0x05C0),
    (0x05C3, 0x05C3),
    (0x05C6, 0x05C6),
    (0x05F3, 0x05F4),
    (0x0609, 0x060A),
    (0x060C, 0x060D),
    (0x061B, 0x061B),
    (0x061E, 0x061F),
    (0x066A, 0x066D),
    (0x06D4, 0x06D4),
    (0x0964, 0x0965),
    (0x2010, 0x2027),
    (0x2030, 0x2043),
    (0x2045, 0x2051),
    (0x2053, 0x205E),
    (0x2E00, 0x2E5D),
    (0x3001, 0x3003),
    (0x3008, 0x3011),
    (0x3014, 0x301F),
    (0x3030, 0x3030),
    (0x303D, 0x303D),
    (0x30A0, 0x30A0),
    (0x30FB, 0x30FB),
    (0xFE10, 0xFE19),
    (0xFE30, 0xFE52),
    (0xFE54, 0xFE61),
    (0xFE63, 0xFE63),
    (0xFE68, 0xFE68),
    (0xFE6A, 0xFE6B),
    (0xFF01, 0xFF03),
    (0xFF05, 0xFF0A),
    (0xFF0C, 0xFF0F),
    (0xFF1A, 0xFF1B),
    (0xFF1F, 0xFF20),
    (0xFF3B, 0xFF3D),
    (0xFF3F, 0xFF3F),
    (0xFF5B, 0xFF5B),
    (0xFF5D, 0xFF5D),
    (0xFF5F, 0xFF65),
];

#[inline]
pub(super) fn is_unicode_decimal_digit(ch: char) -> bool {
    if ch.is_ascii() {
        ch.is_ascii_digit()
    } else {
        in_cp_ranges(ch as u32, UNICODE_ND_RANGES)
    }
}

#[inline]
pub(super) fn is_unicode_punct(ch: char) -> bool {
    if ch.is_ascii() {
        ch.is_ascii_punctuation()
    } else {
        in_cp_ranges(ch as u32, UNICODE_PUNCT_RANGES)
    }
}

#[inline]
pub(super) fn is_unicode_blank(ch: char) -> bool {
    matches!(
        ch,
        ' ' | '\t'
            | '\u{00A0}'
            | '\u{1680}'
            | '\u{2000}'..='\u{200A}'
            | '\u{202F}'
            | '\u{205F}'
            | '\u{3000}'
    )
}

/// Unicode 17.0 `CaseFolding.txt` (C+F) 1-to-1 delta over `char::to_lowercase()`,
/// excluding the Cherokee ranges handled arithmetically in [`FoldedChars::of`].
const CASEFOLD_DELTA_1: &[(u16, u16)] = &[
    (0x00B5, 0x03BC),
    (0x017F, 0x0073),
    (0x0345, 0x03B9),
    (0x03C2, 0x03C3),
    (0x03D0, 0x03B2),
    (0x03D1, 0x03B8),
    (0x03D5, 0x03C6),
    (0x03D6, 0x03C0),
    (0x03F0, 0x03BA),
    (0x03F1, 0x03C1),
    (0x03F5, 0x03B5),
    (0x1C80, 0x0432),
    (0x1C81, 0x0434),
    (0x1C82, 0x043E),
    (0x1C83, 0x0441),
    (0x1C84, 0x0442),
    (0x1C85, 0x0442),
    (0x1C86, 0x044A),
    (0x1C87, 0x0463),
    (0x1C88, 0xA64B),
    (0x1E9B, 0x1E61),
    (0x1FBE, 0x03B9),
];

/// Unicode 17.0 `CaseFolding.txt` (C+F) 1-to-2 delta over `char::to_lowercase()`.
const CASEFOLD_DELTA_2: &[(u16, [u16; 2])] = &[
    (0x00DF, [0x0073, 0x0073]),
    (0x0149, [0x02BC, 0x006E]),
    (0x01F0, [0x006A, 0x030C]),
    (0x0587, [0x0565, 0x0582]),
    (0x1E96, [0x0068, 0x0331]),
    (0x1E97, [0x0074, 0x0308]),
    (0x1E98, [0x0077, 0x030A]),
    (0x1E99, [0x0079, 0x030A]),
    (0x1E9A, [0x0061, 0x02BE]),
    (0x1E9E, [0x0073, 0x0073]),
    (0x1F50, [0x03C5, 0x0313]),
    (0x1F80, [0x1F00, 0x03B9]),
    (0x1F81, [0x1F01, 0x03B9]),
    (0x1F82, [0x1F02, 0x03B9]),
    (0x1F83, [0x1F03, 0x03B9]),
    (0x1F84, [0x1F04, 0x03B9]),
    (0x1F85, [0x1F05, 0x03B9]),
    (0x1F86, [0x1F06, 0x03B9]),
    (0x1F87, [0x1F07, 0x03B9]),
    (0x1F88, [0x1F00, 0x03B9]),
    (0x1F89, [0x1F01, 0x03B9]),
    (0x1F8A, [0x1F02, 0x03B9]),
    (0x1F8B, [0x1F03, 0x03B9]),
    (0x1F8C, [0x1F04, 0x03B9]),
    (0x1F8D, [0x1F05, 0x03B9]),
    (0x1F8E, [0x1F06, 0x03B9]),
    (0x1F8F, [0x1F07, 0x03B9]),
    (0x1F90, [0x1F20, 0x03B9]),
    (0x1F91, [0x1F21, 0x03B9]),
    (0x1F92, [0x1F22, 0x03B9]),
    (0x1F93, [0x1F23, 0x03B9]),
    (0x1F94, [0x1F24, 0x03B9]),
    (0x1F95, [0x1F25, 0x03B9]),
    (0x1F96, [0x1F26, 0x03B9]),
    (0x1F97, [0x1F27, 0x03B9]),
    (0x1F98, [0x1F20, 0x03B9]),
    (0x1F99, [0x1F21, 0x03B9]),
    (0x1F9A, [0x1F22, 0x03B9]),
    (0x1F9B, [0x1F23, 0x03B9]),
    (0x1F9C, [0x1F24, 0x03B9]),
    (0x1F9D, [0x1F25, 0x03B9]),
    (0x1F9E, [0x1F26, 0x03B9]),
    (0x1F9F, [0x1F27, 0x03B9]),
    (0x1FA0, [0x1F60, 0x03B9]),
    (0x1FA1, [0x1F61, 0x03B9]),
    (0x1FA2, [0x1F62, 0x03B9]),
    (0x1FA3, [0x1F63, 0x03B9]),
    (0x1FA4, [0x1F64, 0x03B9]),
    (0x1FA5, [0x1F65, 0x03B9]),
    (0x1FA6, [0x1F66, 0x03B9]),
    (0x1FA7, [0x1F67, 0x03B9]),
    (0x1FA8, [0x1F60, 0x03B9]),
    (0x1FA9, [0x1F61, 0x03B9]),
    (0x1FAA, [0x1F62, 0x03B9]),
    (0x1FAB, [0x1F63, 0x03B9]),
    (0x1FAC, [0x1F64, 0x03B9]),
    (0x1FAD, [0x1F65, 0x03B9]),
    (0x1FAE, [0x1F66, 0x03B9]),
    (0x1FAF, [0x1F67, 0x03B9]),
    (0x1FB2, [0x1F70, 0x03B9]),
    (0x1FB3, [0x03B1, 0x03B9]),
    (0x1FB4, [0x03AC, 0x03B9]),
    (0x1FB6, [0x03B1, 0x0342]),
    (0x1FBC, [0x03B1, 0x03B9]),
    (0x1FC2, [0x1F74, 0x03B9]),
    (0x1FC3, [0x03B7, 0x03B9]),
    (0x1FC4, [0x03AE, 0x03B9]),
    (0x1FC6, [0x03B7, 0x0342]),
    (0x1FCC, [0x03B7, 0x03B9]),
    (0x1FD6, [0x03B9, 0x0342]),
    (0x1FE4, [0x03C1, 0x0313]),
    (0x1FE6, [0x03C5, 0x0342]),
    (0x1FF2, [0x1F7C, 0x03B9]),
    (0x1FF3, [0x03C9, 0x03B9]),
    (0x1FF4, [0x03CE, 0x03B9]),
    (0x1FF6, [0x03C9, 0x0342]),
    (0x1FFC, [0x03C9, 0x03B9]),
    (0xFB00, [0x0066, 0x0066]),
    (0xFB01, [0x0066, 0x0069]),
    (0xFB02, [0x0066, 0x006C]),
    (0xFB05, [0x0073, 0x0074]),
    (0xFB06, [0x0073, 0x0074]),
    (0xFB13, [0x0574, 0x0576]),
    (0xFB14, [0x0574, 0x0565]),
    (0xFB15, [0x0574, 0x056B]),
    (0xFB16, [0x057E, 0x0576]),
    (0xFB17, [0x0574, 0x056D]),
];

/// Unicode 17.0 `CaseFolding.txt` (C+F) 1-to-3 delta over `char::to_lowercase()`.
const CASEFOLD_DELTA_3: &[(u16, [u16; 3])] = &[
    (0x0390, [0x03B9, 0x0308, 0x0301]),
    (0x03B0, [0x03C5, 0x0308, 0x0301]),
    (0x1F52, [0x03C5, 0x0313, 0x0300]),
    (0x1F54, [0x03C5, 0x0313, 0x0301]),
    (0x1F56, [0x03C5, 0x0313, 0x0342]),
    (0x1FB7, [0x03B1, 0x0342, 0x03B9]),
    (0x1FC7, [0x03B7, 0x0342, 0x03B9]),
    (0x1FD2, [0x03B9, 0x0308, 0x0300]),
    (0x1FD3, [0x03B9, 0x0308, 0x0301]),
    (0x1FD7, [0x03B9, 0x0308, 0x0342]),
    (0x1FE2, [0x03C5, 0x0308, 0x0300]),
    (0x1FE3, [0x03C5, 0x0308, 0x0301]),
    (0x1FE7, [0x03C5, 0x0308, 0x0342]),
    (0x1FF7, [0x03C9, 0x0342, 0x03B9]),
    (0xFB03, [0x0066, 0x0066, 0x0069]),
    (0xFB04, [0x0066, 0x0066, 0x006C]),
];

/// Zero-allocation stack buffer holding the complete Unicode 17.0 full
/// case-folding (`CaseFolding.txt` C+F) of a single scalar (at most 3 scalars
/// in Unicode; 4th slot reserved for safety).
#[derive(Debug, Clone, Copy)]
pub struct FoldedChars {
    buf: [char; 4],
    len: u8,
    idx: u8,
}

impl FoldedChars {
    #[inline]
    pub const fn empty() -> Self {
        FoldedChars {
            buf: ['\0'; 4],
            len: 0,
            idx: 0,
        }
    }

    #[inline]
    pub fn of(ch: char) -> Self {
        let mut buf = ['\0'; 4];
        if ch.is_ascii() {
            buf[0] = ch.to_ascii_lowercase();
            return FoldedChars { buf, len: 1, idx: 0 };
        }
        let cp = ch as u32;
        if cp <= 0xFB17 {
            // Cherokee CaseFolding.txt C+F maps uppercase to itself and folds
            // lowercase back to uppercase (opposite of `char::to_lowercase()`).
            if (0x13A0..=0x13F5).contains(&cp) {
                buf[0] = ch;
                return FoldedChars { buf, len: 1, idx: 0 };
            }
            if (0x13F8..=0x13FD).contains(&cp) {
                buf[0] = char::from_u32(cp - 8).unwrap_or(ch);
                return FoldedChars { buf, len: 1, idx: 0 };
            }
            if (0xAB70..=0xABBF).contains(&cp) {
                buf[0] = char::from_u32(cp - 0x97D0).unwrap_or(ch);
                return FoldedChars { buf, len: 1, idx: 0 };
            }
            let key = cp as u16;
            if let Ok(i) = CASEFOLD_DELTA_1.binary_search_by_key(&key, |&(k, _)| k) {
                buf[0] = char::from_u32(CASEFOLD_DELTA_1[i].1 as u32).unwrap_or(ch);
                return FoldedChars { buf, len: 1, idx: 0 };
            }
            if let Ok(i) = CASEFOLD_DELTA_2.binary_search_by_key(&key, |&(k, _)| k) {
                let pair = CASEFOLD_DELTA_2[i].1;
                buf[0] = char::from_u32(pair[0] as u32).unwrap_or(ch);
                buf[1] = char::from_u32(pair[1] as u32).unwrap_or(ch);
                return FoldedChars { buf, len: 2, idx: 0 };
            }
            if let Ok(i) = CASEFOLD_DELTA_3.binary_search_by_key(&key, |&(k, _)| k) {
                let triple = CASEFOLD_DELTA_3[i].1;
                buf[0] = char::from_u32(triple[0] as u32).unwrap_or(ch);
                buf[1] = char::from_u32(triple[1] as u32).unwrap_or(ch);
                buf[2] = char::from_u32(triple[2] as u32).unwrap_or(ch);
                return FoldedChars { buf, len: 3, idx: 0 };
            }
        }
        let mut len = 0u8;
        for lc in ch.to_lowercase() {
            if (len as usize) < buf.len() {
                buf[len as usize] = lc;
                len += 1;
            }
        }
        FoldedChars { buf, len, idx: 0 }
    }

    #[inline]
    pub fn as_slice(&self) -> &[char] {
        &self.buf[self.idx as usize..self.len as usize]
    }

    #[inline]
    pub fn as_single(&self) -> Option<char> {
        if self.len - self.idx == 1 {
            Some(self.buf[self.idx as usize])
        } else {
            None
        }
    }

    #[inline]
    pub fn next_char(&mut self) -> Option<char> {
        if self.idx < self.len {
            let c = self.buf[self.idx as usize];
            self.idx += 1;
            Some(c)
        } else {
            None
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.idx >= self.len
    }
}

#[inline]
pub(super) fn eq_char(a: char, b: char, ignore_case: bool, ascii: bool) -> bool {
    if a == b {
        true
    } else if ignore_case {
        if ascii {
            a.is_ascii() && b.is_ascii() && a.eq_ignore_ascii_case(&b)
        } else {
            FoldedChars::of(a).as_slice() == FoldedChars::of(b).as_slice()
        }
    } else {
        false
    }
}

#[inline]
pub(super) fn is_word_char(ch: char, ascii: bool) -> bool {
    if ascii {
        ch.is_ascii_alphanumeric() || ch == '_'
    } else {
        ch.is_alphanumeric() || ch == '_'
    }
}

#[inline]
pub(super) fn is_ws_char(ch: char, ascii: bool) -> bool {
    if ascii {
        matches!(ch, ' ' | '\t' | '\n' | '\r' | '\x0B' | '\x0C')
    } else {
        ch.is_whitespace()
    }
}
