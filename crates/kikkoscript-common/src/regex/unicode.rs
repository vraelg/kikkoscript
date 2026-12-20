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

/// Zero-allocation stack buffer holding the Unicode full case-folding (C+F)
/// of a single scalar (at most 3 scalars in Unicode; 4th slot reserved for safety).
#[derive(Clone, Copy)]
pub(super) struct FoldedChars {
    buf: [char; 4],
    len: u8,
    idx: u8,
}

impl FoldedChars {
    #[inline]
    pub(super) const fn empty() -> Self {
        FoldedChars {
            buf: ['\0'; 4],
            len: 0,
            idx: 0,
        }
    }

    #[inline]
    pub(super) fn of(ch: char) -> Self {
        let mut buf = ['\0'; 4];
        let mut len = 0u8;
        match ch {
            '\u{00DF}' | '\u{1E9E}' => {
                buf[0] = 's';
                buf[1] = 's';
                len = 2;
            }
            '\u{0130}' => {
                buf[0] = 'i';
                buf[1] = '\u{0307}';
                len = 2;
            }
            '\u{03C2}' => {
                buf[0] = '\u{03C3}';
                len = 1;
            }
            '\u{0149}' => {
                buf[0] = '\u{02BC}';
                buf[1] = 'n';
                len = 2;
            }
            '\u{01F0}' => {
                buf[0] = 'j';
                buf[1] = '\u{030C}';
                len = 2;
            }
            '\u{0390}' => {
                buf[0] = '\u{03B9}';
                buf[1] = '\u{0308}';
                buf[2] = '\u{0301}';
                len = 3;
            }
            '\u{03B0}' => {
                buf[0] = '\u{03C5}';
                buf[1] = '\u{0308}';
                buf[2] = '\u{0301}';
                len = 3;
            }
            '\u{0587}' => {
                buf[0] = '\u{0565}';
                buf[1] = '\u{0582}';
                len = 2;
            }
            '\u{FB00}' => {
                buf[0] = 'f';
                buf[1] = 'f';
                len = 2;
            }
            '\u{FB01}' => {
                buf[0] = 'f';
                buf[1] = 'i';
                len = 2;
            }
            '\u{FB02}' => {
                buf[0] = 'f';
                buf[1] = 'l';
                len = 2;
            }
            '\u{FB03}' => {
                buf[0] = 'f';
                buf[1] = 'f';
                buf[2] = 'i';
                len = 3;
            }
            '\u{FB04}' => {
                buf[0] = 'f';
                buf[1] = 'f';
                buf[2] = 'l';
                len = 3;
            }
            '\u{FB05}' | '\u{FB06}' => {
                buf[0] = 's';
                buf[1] = 't';
                len = 2;
            }
            _ => {
                for lc in ch.to_lowercase() {
                    if (len as usize) < buf.len() {
                        buf[len as usize] = lc;
                        len += 1;
                    }
                }
            }
        }
        FoldedChars { buf, len, idx: 0 }
    }

    #[inline]
    pub(super) fn next_char(&mut self) -> Option<char> {
        if self.idx < self.len {
            let c = self.buf[self.idx as usize];
            self.idx += 1;
            Some(c)
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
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
            a.to_lowercase().eq(b.to_lowercase())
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
