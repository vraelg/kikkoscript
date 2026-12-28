//! Zero-dependency, `#![no_std]`-compatible Unicode UAX #29 Extended Grapheme
//! Cluster splitter implementing rules GB1–GB13 and GB999 (including Hangul
//! Jamo composition, Indic conjuncts GB9c, `Extended_Pictographic` ZWJ GB11,
//! Control/CR/LF isolation GB4/GB5, SpacingMark/Prepend GB9a/GB9b, and
//! Regional Indicator pairing GB12/GB13).

use alloc::string::String;
#[cfg(test)]
use alloc::{string::ToString, vec::Vec};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Gcb {
    Other,
    Cr,
    Lf,
    Control,
    Extend,
    Zwj,
    RegionalIndicator,
    Prepend,
    SpacingMark,
    L,
    V,
    T,
    Lv,
    Lvt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Incb {
    None,
    Consonant,
    Linker,
    Extend,
}

#[inline]
fn in_ranges(cp: u32, table: &[(u32, u32)]) -> bool {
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

/// Core UAX #29 `Control` code points (excluding CR, LF, ZWJ, ZWNJ, and Prepend).
const CONTROL_RANGES: &[(u32, u32)] = &[
    (0x0000, 0x0009),
    (0x000B, 0x000C),
    (0x000E, 0x001F),
    (0x007F, 0x009F),
    (0x00AD, 0x00AD),
    (0x061C, 0x061C),
    (0x180E, 0x180E),
    (0x200B, 0x200B),
    (0x200E, 0x200F),
    (0x2028, 0x202E),
    (0x2060, 0x206F),
    (0xFEFF, 0xFEFF),
    (0xFFF0, 0xFFFB),
    (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A),
    (0xE0000, 0xE001F),
    (0xE0080, 0xE00FF),
    (0xE01F0, 0xE0FFF),
];

/// Core UAX #29 `Prepend` code points.
const PREPEND_RANGES: &[(u32, u32)] = &[
    (0x0600, 0x0605),
    (0x06DD, 0x06DD),
    (0x070F, 0x070F),
    (0x0890, 0x0891),
    (0x08E2, 0x08E2),
    (0x0D4E, 0x0D4E),
    (0x110BD, 0x110BD),
    (0x110CD, 0x110CD),
    (0x111C2, 0x111C3),
    (0x1193F, 0x1193F),
    (0x11941, 0x11941),
    (0x11A3A, 0x11A3A),
    (0x11A84, 0x11A89),
    (0x11D46, 0x11D46),
    (0x11F02, 0x11F02),
];

/// Core UAX #29 `Extend` code points (combining marks, variation selectors,
/// emoji Fitzpatrick skin-tone modifiers, ZWNJ, and subdivision tag chars).
const EXTEND_RANGES: &[(u32, u32)] = &[
    (0x0300, 0x036F),
    (0x0483, 0x0489),
    (0x0591, 0x05BD),
    (0x05BF, 0x05BF),
    (0x05C1, 0x05C2),
    (0x05C4, 0x05C5),
    (0x05C7, 0x05C7),
    (0x0610, 0x061A),
    (0x064B, 0x065F),
    (0x0670, 0x0670),
    (0x06D6, 0x06DC),
    (0x06DF, 0x06E4),
    (0x06E7, 0x06E8),
    (0x06EA, 0x06ED),
    (0x0711, 0x0711),
    (0x0730, 0x074A),
    (0x07A6, 0x07B0),
    (0x07EB, 0x07F3),
    (0x07FD, 0x07FD),
    (0x0816, 0x0819),
    (0x081B, 0x0823),
    (0x0825, 0x0827),
    (0x0829, 0x082D),
    (0x0859, 0x085B),
    (0x0898, 0x089F),
    (0x08CA, 0x08E1),
    (0x08E3, 0x0902),
    (0x093A, 0x093A),
    (0x093C, 0x093C),
    (0x0941, 0x0948),
    (0x094D, 0x094D),
    (0x0951, 0x0957),
    (0x0962, 0x0963),
    (0x0981, 0x0981),
    (0x09BC, 0x09BC),
    (0x09BE, 0x09BE),
    (0x09C1, 0x09C4),
    (0x09CD, 0x09CD),
    (0x09D7, 0x09D7),
    (0x09E2, 0x09E3),
    (0x09FE, 0x09FE),
    (0x0A01, 0x0A02),
    (0x0A3C, 0x0A3C),
    (0x0A41, 0x0A42),
    (0x0A47, 0x0A48),
    (0x0A4B, 0x0A4D),
    (0x0A51, 0x0A51),
    (0x0A70, 0x0A71),
    (0x0A75, 0x0A75),
    (0x0A81, 0x0A82),
    (0x0ABC, 0x0ABC),
    (0x0AC1, 0x0AC5),
    (0x0AC7, 0x0AC8),
    (0x0ACD, 0x0ACD),
    (0x0AE2, 0x0AE3),
    (0x0AFA, 0x0AFF),
    (0x0B01, 0x0B01),
    (0x0B3C, 0x0B3C),
    (0x0B3E, 0x0B3F),
    (0x0B41, 0x0B44),
    (0x0B4D, 0x0B4D),
    (0x0B55, 0x0B57),
    (0x0B62, 0x0B63),
    (0x0B82, 0x0B82),
    (0x0BBE, 0x0BBE),
    (0x0BC0, 0x0BC0),
    (0x0BCD, 0x0BCD),
    (0x0BD7, 0x0BD7),
    (0x0C00, 0x0C00),
    (0x0C04, 0x0C04),
    (0x0C3C, 0x0C3C),
    (0x0C3E, 0x0C40),
    (0x0C46, 0x0C48),
    (0x0C4A, 0x0C4D),
    (0x0C55, 0x0C56),
    (0x0C62, 0x0C63),
    (0x0C81, 0x0C81),
    (0x0CBC, 0x0CBC),
    (0x0CBF, 0x0CBF),
    (0x0CC2, 0x0CC2),
    (0x0CC6, 0x0CC6),
    (0x0CCC, 0x0CCD),
    (0x0CD5, 0x0CD6),
    (0x0CE2, 0x0CE3),
    (0x0D00, 0x0D01),
    (0x0D3B, 0x0D3C),
    (0x0D3E, 0x0D3E),
    (0x0D41, 0x0D44),
    (0x0D4D, 0x0D4D),
    (0x0D57, 0x0D57),
    (0x0D62, 0x0D63),
    (0x0D81, 0x0D81),
    (0x0DCA, 0x0DCA),
    (0x0DCF, 0x0DCF),
    (0x0DD2, 0x0DD4),
    (0x0DD6, 0x0DD6),
    (0x0DDF, 0x0DDF),
    (0x0E31, 0x0E31),
    (0x0E34, 0x0E3A),
    (0x0E47, 0x0E4E),
    (0x0EB1, 0x0EB1),
    (0x0EB4, 0x0EBC),
    (0x0EC8, 0x0ECE),
    (0x0F18, 0x0F19),
    (0x0F35, 0x0F35),
    (0x0F37, 0x0F37),
    (0x0F39, 0x0F39),
    (0x0F71, 0x0F7E),
    (0x0F80, 0x0F84),
    (0x0F86, 0x0F87),
    (0x0F8D, 0x0F97),
    (0x0F99, 0x0FBC),
    (0x0FC6, 0x0FC6),
    (0x102D, 0x1030),
    (0x1032, 0x1037),
    (0x1039, 0x103A),
    (0x103D, 0x103E),
    (0x1058, 0x1059),
    (0x105E, 0x1060),
    (0x1071, 0x1074),
    (0x1082, 0x1082),
    (0x1085, 0x1086),
    (0x108D, 0x108D),
    (0x109D, 0x109D),
    (0x135D, 0x135F),
    (0x1712, 0x1714),
    (0x1732, 0x1733),
    (0x1752, 0x1753),
    (0x1772, 0x1773),
    (0x17B4, 0x17B5),
    (0x17B7, 0x17BD),
    (0x17C6, 0x17C6),
    (0x17C9, 0x17D3),
    (0x17DD, 0x17DD),
    (0x180B, 0x180D),
    (0x180F, 0x180F),
    (0x1885, 0x1886),
    (0x18A9, 0x18A9),
    (0x1920, 0x1922),
    (0x1927, 0x1928),
    (0x1932, 0x1932),
    (0x1939, 0x193B),
    (0x1A17, 0x1A18),
    (0x1A1B, 0x1A1B),
    (0x1A56, 0x1A56),
    (0x1A58, 0x1A5E),
    (0x1A60, 0x1A60),
    (0x1A62, 0x1A62),
    (0x1A65, 0x1A6C),
    (0x1A73, 0x1A7C),
    (0x1A7F, 0x1A7F),
    (0x1AB0, 0x1AFF),
    (0x1B00, 0x1B03),
    (0x1B34, 0x1B34),
    (0x1B36, 0x1B3A),
    (0x1B3C, 0x1B3C),
    (0x1B42, 0x1B42),
    (0x1B6B, 0x1B73),
    (0x1B80, 0x1B81),
    (0x1BA2, 0x1BA5),
    (0x1BA8, 0x1BA9),
    (0x1BAB, 0x1BAD),
    (0x1BE6, 0x1BE6),
    (0x1BE8, 0x1BE9),
    (0x1BED, 0x1BED),
    (0x1BEF, 0x1BF1),
    (0x1C2C, 0x1C33),
    (0x1C36, 0x1C37),
    (0x1CD0, 0x1CD2),
    (0x1CD4, 0x1CE0),
    (0x1CE2, 0x1CE8),
    (0x1CED, 0x1CED),
    (0x1CF4, 0x1CF4),
    (0x1CF8, 0x1CF9),
    (0x1DC0, 0x1DFF),
    (0x200C, 0x200C), // ZWNJ
    (0x20D0, 0x20F0), // Combining Diacritical Marks for Symbols (incl. keycap 20E3)
    (0x2CEF, 0x2CF1),
    (0x2D7F, 0x2D7F),
    (0x2DE0, 0x2DFF),
    (0x302A, 0x302F),
    (0x3099, 0x309A), // Kana voiced sound marks
    (0xA66F, 0xA672),
    (0xA674, 0xA67D),
    (0xA69E, 0xA69F),
    (0xA6F0, 0xA6F1),
    (0xA802, 0xA802),
    (0xA806, 0xA806),
    (0xA80B, 0xA80B),
    (0xA825, 0xA826),
    (0xA82C, 0xA82C),
    (0xA8C4, 0xA8C5),
    (0xA8E0, 0xA8F1),
    (0xA8FF, 0xA8FF),
    (0xA926, 0xA92D),
    (0xA947, 0xA951),
    (0xA980, 0xA982),
    (0xA9B3, 0xA9B3),
    (0xA9B6, 0xA9B9),
    (0xA9BC, 0xA9BD),
    (0xA9E5, 0xA9E5),
    (0xAA29, 0xAA2E),
    (0xAA31, 0xAA32),
    (0xAA35, 0xAA36),
    (0xAA43, 0xAA43),
    (0xAA4C, 0xAA4C),
    (0xAA7C, 0xAA7C),
    (0xAAB0, 0xAAB0),
    (0xAAB2, 0xAAB4),
    (0xAAB7, 0xAAB8),
    (0xAABE, 0xAABF),
    (0xAAC1, 0xAAC1),
    (0xAAEC, 0xAAED),
    (0xAAF6, 0xAAF6),
    (0xABE5, 0xABE5),
    (0xABE8, 0xABE8),
    (0xABED, 0xABED),
    (0xFB1E, 0xFB1E),
    (0xFE00, 0xFE0F), // Variation Selectors
    (0xFE20, 0xFE2F), // Combining Half Marks
    (0xFF9E, 0xFF9F), // Halfwidth Katakana voiced marks
    (0x101FD, 0x101FD),
    (0x102E0, 0x102E0),
    (0x10376, 0x1037A),
    (0x10A01, 0x10A03),
    (0x10A05, 0x10A06),
    (0x10A0C, 0x10A0F),
    (0x10A38, 0x10A3A),
    (0x10A3F, 0x10A3F),
    (0x10AE5, 0x10AE6),
    (0x10D24, 0x10D27),
    (0x10EAB, 0x10EAC),
    (0x10EFD, 0x10EFF),
    (0x10F46, 0x10F50),
    (0x10F82, 0x10F85),
    (0x11001, 0x11001),
    (0x11038, 0x11046),
    (0x11070, 0x11070),
    (0x11073, 0x11074),
    (0x1107F, 0x11081),
    (0x110B3, 0x110B6),
    (0x110B9, 0x110BA),
    (0x110C2, 0x110C2),
    (0x11100, 0x11102),
    (0x11127, 0x1112B),
    (0x1112D, 0x11134),
    (0x11173, 0x11173),
    (0x11180, 0x11181),
    (0x111B6, 0x111BE),
    (0x111C9, 0x111CC),
    (0x111CF, 0x111CF),
    (0x1122F, 0x11231),
    (0x11234, 0x11234),
    (0x11236, 0x11237),
    (0x1123E, 0x1123E),
    (0x11241, 0x11241),
    (0x112DF, 0x112DF),
    (0x112E3, 0x112EA),
    (0x11300, 0x11301),
    (0x1133B, 0x1133C),
    (0x1133E, 0x1133E),
    (0x11340, 0x11340),
    (0x11357, 0x11357),
    (0x11366, 0x1136C),
    (0x11370, 0x11374),
    (0x11438, 0x1143F),
    (0x11442, 0x11444),
    (0x11446, 0x11446),
    (0x1145E, 0x1145E),
    (0x114B0, 0x114B0),
    (0x114B3, 0x114B8),
    (0x114BA, 0x114BA),
    (0x114BD, 0x114BD),
    (0x114BF, 0x114C0),
    (0x114C2, 0x114C3),
    (0x115AF, 0x115B5),
    (0x115BC, 0x115BD),
    (0x115BF, 0x115C0),
    (0x115DC, 0x115DD),
    (0x11633, 0x1163A),
    (0x1163D, 0x1163D),
    (0x1163F, 0x11640),
    (0x116AB, 0x116AB),
    (0x116AD, 0x116AD),
    (0x116B0, 0x116B5),
    (0x116B7, 0x116B7),
    (0x1171D, 0x1171F),
    (0x11722, 0x11725),
    (0x11727, 0x1172B),
    (0x1182F, 0x11837),
    (0x11839, 0x1183A),
    (0x1193B, 0x1193E),
    (0x11943, 0x11943),
    (0x119D4, 0x119D7),
    (0x119DA, 0x119DB),
    (0x119E0, 0x119E0),
    (0x11A01, 0x11A0A),
    (0x11A33, 0x11A38),
    (0x11A3B, 0x11A3E),
    (0x11A47, 0x11A47),
    (0x11A51, 0x11A56),
    (0x11A59, 0x11A5B),
    (0x11A8A, 0x11A96),
    (0x11A98, 0x11A99),
    (0x11C30, 0x11C36),
    (0x11C38, 0x11C3D),
    (0x11C3F, 0x11C3F),
    (0x11C92, 0x11CA7),
    (0x11CAA, 0x11CB0),
    (0x11CB2, 0x11CB3),
    (0x11CB5, 0x11CB6),
    (0x11D31, 0x11D36),
    (0x11D3A, 0x11D3A),
    (0x11D3C, 0x11D3D),
    (0x11D3F, 0x11D45),
    (0x11D47, 0x11D47),
    (0x11D90, 0x11D91),
    (0x11D95, 0x11D95),
    (0x11D97, 0x11D97),
    (0x11EF3, 0x11EF4),
    (0x11F00, 0x11F01),
    (0x11F36, 0x11F3A),
    (0x11F40, 0x11F40),
    (0x11F42, 0x11F42),
    (0x13440, 0x13440),
    (0x13447, 0x13455),
    (0x16AF0, 0x16AF4),
    (0x16B30, 0x16B36),
    (0x16F4F, 0x16F4F),
    (0x16F8F, 0x16F92),
    (0x16FE4, 0x16FE4),
    (0x1BC9D, 0x1BC9E),
    (0x1CF00, 0x1CF2D),
    (0x1CF30, 0x1CF46),
    (0x1D165, 0x1D169),
    (0x1D16E, 0x1D172),
    (0x1D17B, 0x1D182),
    (0x1D185, 0x1D18B),
    (0x1D1AA, 0x1D1AD),
    (0x1D242, 0x1D244),
    (0x1DA00, 0x1DA36),
    (0x1DA3B, 0x1DA6C),
    (0x1DA75, 0x1DA75),
    (0x1DA84, 0x1DA84),
    (0x1DA9B, 0x1DA9F),
    (0x1DAA1, 0x1DAAF),
    (0x1E000, 0x1E006),
    (0x1E008, 0x1E018),
    (0x1E01B, 0x1E021),
    (0x1E023, 0x1E024),
    (0x1E026, 0x1E02A),
    (0x1E08F, 0x1E08F),
    (0x1E130, 0x1E136),
    (0x1E2AE, 0x1E2AE),
    (0x1E2EC, 0x1E2EF),
    (0x1E4EC, 0x1E4EF),
    (0x1E8D0, 0x1E8D6),
    (0x1E944, 0x1E94A),
    (0x1F3FB, 0x1F3FF), // Emoji Fitzpatrick skin-tone modifiers
    (0xE0020, 0xE007F), // Tag characters (subdivision flags)
    (0xE0100, 0xE01EF), // Variation Selectors Supplement
];

/// Core UAX #29 `SpacingMark` code points (Indic/Southeast Asian vowel signs).
const SPACING_MARK_RANGES: &[(u32, u32)] = &[
    (0x0903, 0x0903),
    (0x093B, 0x093B),
    (0x093E, 0x0940),
    (0x0949, 0x094C),
    (0x094E, 0x094F),
    (0x0982, 0x0983),
    (0x09BF, 0x09C0),
    (0x09C7, 0x09C8),
    (0x09CB, 0x09CC),
    (0x0A03, 0x0A03),
    (0x0A3E, 0x0A40),
    (0x0A83, 0x0A83),
    (0x0ABE, 0x0AC0),
    (0x0AC9, 0x0AC9),
    (0x0ACB, 0x0ACC),
    (0x0B02, 0x0B03),
    (0x0B40, 0x0B40),
    (0x0B47, 0x0B48),
    (0x0B4B, 0x0B4C),
    (0x0BBF, 0x0BBF),
    (0x0BC1, 0x0BC2),
    (0x0BC6, 0x0BC8),
    (0x0BCA, 0x0BCC),
    (0x0C01, 0x0C03),
    (0x0C41, 0x0C44),
    (0x0C82, 0x0C83),
    (0x0CBE, 0x0CBE),
    (0x0CC0, 0x0CC1),
    (0x0CC3, 0x0CC4),
    (0x0CC7, 0x0CC8),
    (0x0CCA, 0x0CCB),
    (0x0D02, 0x0D03),
    (0x0D3F, 0x0D40),
    (0x0D46, 0x0D48),
    (0x0D4A, 0x0D4C),
    (0x0D82, 0x0D83),
    (0x0DD0, 0x0DD1),
    (0x0DD8, 0x0DDE),
    (0x0DF2, 0x0DF3),
    (0x0E33, 0x0E33),
    (0x0EB3, 0x0EB3),
    (0x0F3E, 0x0F3F),
    (0x0F7F, 0x0F7F),
    (0x1031, 0x1031),
    (0x103B, 0x103C),
    (0x1056, 0x1057),
    (0x1084, 0x1084),
    (0x17B6, 0x17B6),
    (0x17BE, 0x17C5),
    (0x17C7, 0x17C8),
    (0x1923, 0x1926),
    (0x1929, 0x192B),
    (0x1930, 0x1931),
    (0x1933, 0x1938),
    (0x1A19, 0x1A1A),
    (0x1A55, 0x1A55),
    (0x1A57, 0x1A57),
    (0x1A6D, 0x1A72),
    (0x1B04, 0x1B04),
    (0x1B35, 0x1B35),
    (0x1B3B, 0x1B3B),
    (0x1B3D, 0x1B41),
    (0x1B43, 0x1B44),
    (0x1B82, 0x1B82),
    (0x1BA1, 0x1BA1),
    (0x1BA6, 0x1BA7),
    (0x1BAA, 0x1BAA),
    (0x1BE7, 0x1BE7),
    (0x1BEA, 0x1BEC),
    (0x1BEE, 0x1BEE),
    (0x1BF2, 0x1BF3),
    (0x1C24, 0x1C2B),
    (0x1C34, 0x1C35),
    (0x1CE1, 0x1CE1),
    (0x1CF7, 0x1CF7),
    (0xA823, 0xA824),
    (0xA827, 0xA827),
    (0xA880, 0xA881),
    (0xA8B4, 0xA8C3),
    (0xA952, 0xA953),
    (0xA983, 0xA983),
    (0xA9B4, 0xA9B5),
    (0xA9BA, 0xA9BB),
    (0xA9BD, 0xA9C0),
    (0xAA2F, 0xAA30),
    (0xAA33, 0xAA34),
    (0xAA4D, 0xAA4D),
    (0xAAEB, 0xAAEB),
    (0xAAEE, 0xAAEF),
    (0xAAF5, 0xAAF5),
    (0xABE3, 0xABE4),
    (0xABE6, 0xABE7),
    (0xABE9, 0xABEA),
    (0xABEC, 0xABEC),
    (0x11000, 0x11000),
    (0x11002, 0x11002),
    (0x11082, 0x11082),
    (0x110B0, 0x110B2),
    (0x110B7, 0x110B8),
    (0x1112C, 0x1112C),
    (0x11145, 0x11146),
    (0x11182, 0x11182),
    (0x111B3, 0x111B5),
    (0x111BF, 0x111C0),
    (0x111CE, 0x111CE),
    (0x1122C, 0x1122E),
    (0x11232, 0x11233),
    (0x11235, 0x11235),
    (0x112E0, 0x112E2),
    (0x11302, 0x11303),
    (0x1133F, 0x1133F),
    (0x11341, 0x11344),
    (0x11347, 0x11348),
    (0x1134B, 0x1134D),
    (0x11362, 0x11363),
    (0x11435, 0x11437),
    (0x11440, 0x11441),
    (0x11445, 0x11445),
    (0x114B1, 0x114B2),
    (0x114B9, 0x114B9),
    (0x114BB, 0x114BC),
    (0x114BE, 0x114BE),
    (0x114C1, 0x114C1),
    (0x115B0, 0x115B1),
    (0x115B8, 0x115BB),
    (0x115BE, 0x115BE),
    (0x11630, 0x11632),
    (0x1163B, 0x1163C),
    (0x1163E, 0x1163E),
    (0x116AC, 0x116AC),
    (0x116AE, 0x116AF),
    (0x116B6, 0x116B6),
    (0x11720, 0x11721),
    (0x11726, 0x11726),
    (0x1182C, 0x1182E),
    (0x11838, 0x11838),
    (0x11931, 0x11935),
    (0x11937, 0x11938),
    (0x1193D, 0x1193D),
    (0x11940, 0x11940),
    (0x11942, 0x11942),
    (0x119D1, 0x119D3),
    (0x119DC, 0x119DF),
    (0x119E4, 0x119E4),
    (0x11A39, 0x11A39),
    (0x11A57, 0x11A58),
    (0x11A97, 0x11A97),
    (0x11C2F, 0x11C2F),
    (0x11C3E, 0x11C3E),
    (0x11CA9, 0x11CA9),
    (0x11CB1, 0x11CB1),
    (0x11CB4, 0x11CB4),
    (0x11D8A, 0x11D8E),
    (0x11D93, 0x11D94),
    (0x11D96, 0x11D96),
    (0x11EF5, 0x11EF6),
    (0x11F03, 0x11F03),
    (0x11F34, 0x11F35),
    (0x11F3E, 0x11F3F),
    (0x11F41, 0x11F41),
];

/// Exact Unicode 15.1 `Extended_Pictographic` ranges (for GB11 ZWJ emoji
/// sequences; excludes Regional Indicators `1F1E6..=1F1FF` and non-pictographic gaps).
const EXTENDED_PICTOGRAPHIC_RANGES: &[(u32, u32)] = &[
    (0x00A9, 0x00A9),
    (0x00AE, 0x00AE),
    (0x203C, 0x203C),
    (0x2049, 0x2049),
    (0x2122, 0x2122),
    (0x2139, 0x2139),
    (0x2194, 0x2199),
    (0x21A9, 0x21AA),
    (0x231A, 0x231B),
    (0x2328, 0x2328),
    (0x2388, 0x2388),
    (0x23CF, 0x23CF),
    (0x23E9, 0x23F3),
    (0x23F8, 0x23FA),
    (0x24C2, 0x24C2),
    (0x25AA, 0x25AB),
    (0x25B6, 0x25B6),
    (0x25C0, 0x25C0),
    (0x25FB, 0x25FE),
    (0x2600, 0x2605),
    (0x2607, 0x2612),
    (0x2614, 0x2685),
    (0x2690, 0x2705),
    (0x2708, 0x2712),
    (0x2714, 0x2714),
    (0x2716, 0x2716),
    (0x271D, 0x271D),
    (0x2721, 0x2721),
    (0x2728, 0x2728),
    (0x2733, 0x2734),
    (0x2744, 0x2744),
    (0x2747, 0x2747),
    (0x274C, 0x274C),
    (0x274E, 0x274E),
    (0x2753, 0x2755),
    (0x2757, 0x2757),
    (0x2763, 0x2767),
    (0x2795, 0x2797),
    (0x27A1, 0x27A1),
    (0x27B0, 0x27B0),
    (0x27BF, 0x27BF),
    (0x2934, 0x2935),
    (0x2B05, 0x2B07),
    (0x2B1B, 0x2B1C),
    (0x2B50, 0x2B50),
    (0x2B55, 0x2B55),
    (0x3030, 0x3030),
    (0x303D, 0x303D),
    (0x3297, 0x3297),
    (0x3299, 0x3299),
    (0x1F000, 0x1F0FF),
    (0x1F10D, 0x1F10F),
    (0x1F12F, 0x1F12F),
    (0x1F16C, 0x1F171),
    (0x1F17E, 0x1F17F),
    (0x1F18E, 0x1F18E),
    (0x1F191, 0x1F19A),
    (0x1F1AD, 0x1F1E5),
    (0x1F201, 0x1F20F),
    (0x1F21A, 0x1F21A),
    (0x1F22F, 0x1F22F),
    (0x1F232, 0x1F23A),
    (0x1F23C, 0x1F23F),
    (0x1F249, 0x1F3FA),
    (0x1F400, 0x1F53D),
    (0x1F546, 0x1F64F),
    (0x1F680, 0x1F6FF),
    (0x1F774, 0x1F77F),
    (0x1F7D5, 0x1F7FF),
    (0x1F80C, 0x1F80F),
    (0x1F848, 0x1F84F),
    (0x1F85A, 0x1F85F),
    (0x1F888, 0x1F88F),
    (0x1F8AE, 0x1F8FF),
    (0x1F90C, 0x1F93A),
    (0x1F93C, 0x1F945),
    (0x1F947, 0x1FAFF),
    (0x1FC00, 0x1FFFD),
];

/// Indic Conjunct_Break = Linker (viramas/halants for GB9c).
const INCB_LINKER: &[(u32, u32)] = &[
    (0x094D, 0x094D), // Devanagari virama
    (0x09CD, 0x09CD), // Bengali virama
    (0x0ACD, 0x0ACD), // Gujarati virama
    (0x0B4D, 0x0B4D), // Oriya virama
    (0x0C4D, 0x0C4D), // Telugu virama
    (0x0D4D, 0x0D4D), // Malayalam virama
];

/// Indic Conjunct_Break = Consonant (core Devanagari/Bengali/Gujarati/Oriya/Telugu/Malayalam).
const INCB_CONSONANT: &[(u32, u32)] = &[
    (0x0915, 0x0939),
    (0x0958, 0x095F),
    (0x0978, 0x097F),
    (0x0995, 0x09A8),
    (0x09AA, 0x09B0),
    (0x09B2, 0x09B2),
    (0x09B6, 0x09B9),
    (0x09DC, 0x09DD),
    (0x09DF, 0x09DF),
    (0x09F0, 0x09F1),
    (0x0A95, 0x0AA8),
    (0x0AAA, 0x0AB0),
    (0x0AB2, 0x0AB3),
    (0x0AB5, 0x0AB9),
    (0x0B15, 0x0B28),
    (0x0B2A, 0x0B30),
    (0x0B32, 0x0B33),
    (0x0B35, 0x0B39),
    (0x0B5C, 0x0B5D),
    (0x0B5F, 0x0B5F),
    (0x0B71, 0x0B71),
    (0x0C15, 0x0C28),
    (0x0C2A, 0x0C39),
    (0x0C58, 0x0C5A),
    (0x0D15, 0x0D3A),
];

#[inline]
fn is_extended_pictographic(c: char) -> bool {
    in_ranges(c as u32, EXTENDED_PICTOGRAPHIC_RANGES)
}

#[inline]
fn classify_gcb(c: char) -> Gcb {
    let cp = c as u32;
    if cp == 0x000D {
        return Gcb::Cr;
    }
    if cp == 0x000A {
        return Gcb::Lf;
    }
    if cp == 0x200D {
        return Gcb::Zwj;
    }
    if (0x1F1E6..=0x1F1FF).contains(&cp) {
        return Gcb::RegionalIndicator;
    }
    // Hangul syllables U+AC00..=U+D7A3: LV when (cp - 0xAC00) % 28 == 0, else LVT.
    if (0xAC00..=0xD7A3).contains(&cp) {
        return if (cp - 0xAC00) % 28 == 0 {
            Gcb::Lv
        } else {
            Gcb::Lvt
        };
    }
    // Hangul Jamo L, V, T
    if (0x1100..=0x115F).contains(&cp) || (0xA960..=0xA97C).contains(&cp) {
        return Gcb::L;
    }
    if (0x1160..=0x11A7).contains(&cp) || (0xD7B0..=0xD7C6).contains(&cp) {
        return Gcb::V;
    }
    if (0x11A8..=0x11FF).contains(&cp) || (0xD7CB..=0xD7FB).contains(&cp) {
        return Gcb::T;
    }
    if in_ranges(cp, PREPEND_RANGES) {
        return Gcb::Prepend;
    }
    if in_ranges(cp, CONTROL_RANGES) {
        return Gcb::Control;
    }
    if in_ranges(cp, EXTEND_RANGES) {
        return Gcb::Extend;
    }
    if in_ranges(cp, SPACING_MARK_RANGES) {
        return Gcb::SpacingMark;
    }
    Gcb::Other
}

#[inline]
fn classify_incb(c: char, gcb: Gcb) -> Incb {
    let cp = c as u32;
    if in_ranges(cp, INCB_LINKER) {
        Incb::Linker
    } else if in_ranges(cp, INCB_CONSONANT) {
        Incb::Consonant
    } else if gcb == Gcb::Extend || gcb == Gcb::Zwj {
        Incb::Extend
    } else {
        Incb::None
    }
}

/// Zero-allocation iterator yielding `(byte_offset, &str)` for every UAX #29
/// Extended Grapheme Cluster in `s`.
#[derive(Debug, Clone)]
pub struct GraphemeIndices<'a> {
    s: &'a str,
    pos: usize,
}

impl<'a> GraphemeIndices<'a> {
    #[inline]
    pub fn new(s: &'a str) -> Self {
        Self { s, pos: 0 }
    }
}

/// Returns `true` when every byte of `s` is 7-bit ASCII and contains no `\r`
/// (guaranteeing a 1:1 bijection between UTF-8 bytes, Unicode scalars, and
/// UAX #29 Extended Grapheme Clusters, because `\r\n` is the only ASCII
/// multi-byte grapheme cluster under UAX #29 GB3).
#[inline]
pub fn is_flat_ascii(s: &str) -> bool {
    s.bytes().all(|b| b < 0x80 && b != b'\r')
}

/// Returns the end byte offset of the first UAX #29 Extended Grapheme Cluster
/// starting at `pos` inside `s` (or `None` if `pos >= s.len()`).
#[inline]
pub fn next_grapheme_end(s: &str, pos: usize) -> Option<usize> {
    let rest = s.get(pos..)?;
    let (_, cluster) = GraphemeIndices::new(rest).next()?;
    Some(pos + cluster.len())
}

/// Outcome of stepping one UAX #29 Extended Grapheme Cluster with an optional
/// early-abort upper bound and step budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GraphemeStep {
    /// Exact byte offset immediately after the cluster starting at `pos`.
    End(usize),
    /// The cluster continues strictly past the requested `stop_after` offset,
    /// proving `stop_after` is not a UAX #29 grapheme cluster boundary.
    CrossedLimit,
    /// `pos` is at or past `s.len()`.
    Eof,
}

#[inline]
fn debit_grapheme_bytes(
    fwd_bytes: &mut usize,
    add: usize,
    step_budget: &mut Option<&mut usize>,
) -> Result<(), GraphemeBudgetExceeded> {
    *fwd_bytes = fwd_bytes.saturating_add(add);
    if *fwd_bytes >= 64 {
        let steps = *fwd_bytes / 64;
        *fwd_bytes %= 64;
        if let Some(budget) = step_budget.as_deref_mut() {
            if *budget < steps {
                *budget = 0;
                return Err(GraphemeBudgetExceeded);
            }
            *budget -= steps;
        }
    }
    Ok(())
}

struct BreakState {
    prev_gcb: Gcb,
    ri_odd: bool,
    gb11_state: u8,
    gb9c_state: u8,
}

impl BreakState {
    #[inline(always)]
    fn new(first_char: char) -> Self {
        let prev_gcb = classify_gcb(first_char);
        Self {
            prev_gcb,
            ri_odd: prev_gcb == Gcb::RegionalIndicator,
            gb11_state: u8::from(is_extended_pictographic(first_char)),
            gb9c_state: u8::from(classify_incb(first_char, prev_gcb) == Incb::Consonant),
        }
    }

    /// Tests whether UAX #29 rules GB3–GB13/GB999 mandate a cluster break before `c`.
    /// Returns `true` on break; otherwise advances the state machine to incorporate `c`.
    #[inline(always)]
    fn should_break_or_advance(&mut self, c: char) -> bool {
        let cur_gcb = classify_gcb(c);
        let cur_ext_pic = is_extended_pictographic(c);
        let cur_incb = classify_incb(c, cur_gcb);

        let should_break = match (self.prev_gcb, cur_gcb) {
            (Gcb::Cr, Gcb::Lf) => false,
            (Gcb::Control | Gcb::Cr | Gcb::Lf, _) => true,
            (_, Gcb::Control | Gcb::Cr | Gcb::Lf) => true,
            (Gcb::L, Gcb::L | Gcb::V | Gcb::Lv | Gcb::Lvt) => false,
            (Gcb::Lv | Gcb::V, Gcb::V | Gcb::T) => false,
            (Gcb::Lvt | Gcb::T, Gcb::T) => false,
            (_, Gcb::Extend | Gcb::Zwj) => false,
            (_, Gcb::SpacingMark) => false,
            (Gcb::Prepend, _) => false,
            _ if self.gb9c_state == 2 && cur_incb == Incb::Consonant => false,
            _ if self.gb11_state == 2 && cur_ext_pic => false,
            (Gcb::RegionalIndicator, Gcb::RegionalIndicator) if self.ri_odd => false,
            _ => true,
        };
        if should_break {
            return true;
        }

        self.ri_odd = cur_gcb == Gcb::RegionalIndicator && !self.ri_odd;
        self.gb11_state = match self.gb11_state {
            1 => match cur_gcb {
                Gcb::Extend => 1,
                Gcb::Zwj => 2,
                _ => u8::from(cur_ext_pic),
            },
            _ => u8::from(cur_ext_pic),
        };
        self.gb9c_state = match (self.gb9c_state, cur_incb) {
            (_, Incb::Consonant) => 1,
            (1 | 2, Incb::Linker) => 2,
            (1, Incb::Extend) => 1,
            (2, Incb::Extend) => 2,
            _ => 0,
        };
        self.prev_gcb = cur_gcb;
        false
    }
}

fn next_grapheme_end_up_to_opt_budgeted(
    s: &str,
    pos: usize,
    stop_after: Option<usize>,
    fwd_bytes: &mut usize,
    step_budget: &mut Option<&mut usize>,
) -> Result<GraphemeStep, GraphemeBudgetExceeded> {
    let Some(rest) = s.get(pos..) else {
        return Ok(GraphemeStep::Eof);
    };
    let mut iter = rest.char_indices();
    let Some((_, first_char)) = iter.next() else {
        return Ok(GraphemeStep::Eof);
    };
    debit_grapheme_bytes(fwd_bytes, first_char.len_utf8(), step_budget)?;

    let mut state = BreakState::new(first_char);
    for (rel_idx, c) in iter {
        if state.should_break_or_advance(c) {
            return Ok(GraphemeStep::End(pos + rel_idx));
        }
        debit_grapheme_bytes(fwd_bytes, c.len_utf8(), step_budget)?;
        if stop_after.is_some_and(|limit| pos + rel_idx >= limit) {
            return Ok(GraphemeStep::CrossedLimit);
        }
    }

    Ok(GraphemeStep::End(s.len()))
}

/// Steps one UAX #29 Extended Grapheme Cluster from `pos`, ticking `step_budget`
/// once per 64 bytes accumulated in `fwd_bytes` (including inside a single huge
/// Zalgo cluster), and aborting early with [`GraphemeStep::CrossedLimit`] as
/// soon as the cluster crosses strictly past `stop_after`.
pub fn next_grapheme_end_up_to_budgeted(
    s: &str,
    pos: usize,
    stop_after: Option<usize>,
    fwd_bytes: &mut usize,
    step_budget: &mut usize,
) -> Result<GraphemeStep, GraphemeBudgetExceeded> {
    let mut opt = Some(step_budget);
    next_grapheme_end_up_to_opt_budgeted(s, pos, stop_after, fwd_bytes, &mut opt)
}

/// Steps one UAX #29 Extended Grapheme Cluster from `pos`, ticking `step_budget`
/// once per 64 bytes accumulated in `fwd_bytes`.
pub fn next_grapheme_end_budgeted(
    s: &str,
    pos: usize,
    fwd_bytes: &mut usize,
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    match next_grapheme_end_up_to_budgeted(s, pos, None, fwd_bytes, step_budget)? {
        GraphemeStep::End(end) => Ok(Some(end)),
        GraphemeStep::CrossedLimit | GraphemeStep::Eof => Ok(None),
    }
}

/// Returns `true` when UAX #29 rules GB3–GB13 unconditionally guarantee a
/// grapheme cluster break between `prev` and `cur` regardless of any earlier
/// prefix context.
#[inline]
pub fn is_guaranteed_grapheme_break(prev: char, cur: char) -> bool {
    let cur_gcb = classify_gcb(cur);
    if cur_gcb == Gcb::Other
        && !is_extended_pictographic(cur)
        && classify_incb(cur, cur_gcb) == Incb::None
    {
        return classify_gcb(prev) != Gcb::Prepend;
    }
    matches!(cur_gcb, Gcb::Cr | Gcb::Control)
        || (cur_gcb == Gcb::Lf && classify_gcb(prev) != Gcb::Cr)
}

impl<'a> Iterator for GraphemeIndices<'a> {
    type Item = (usize, &'a str);

    fn next(&mut self) -> Option<Self::Item> {
        let rest = self.s.get(self.pos..)?;
        let mut iter = rest.char_indices();
        let (_, first_char) = iter.next()?;
        let start = self.pos;
        let mut state = BreakState::new(first_char);
        for (rel_idx, c) in iter {
            if state.should_break_or_advance(c) {
                self.pos = start + rel_idx;
                return Some((start, &self.s[start..self.pos]));
            }
        }
        self.pos = self.s.len();
        Some((start, &self.s[start..]))
    }
}

/// Splits `s` into UAX #29 Extended Grapheme Clusters.
#[cfg(test)]
pub(super) fn split_graphemes(s: &str) -> Vec<String> {
    GraphemeIndices::new(s).map(|(_, g)| g.to_string()).collect()
}

/// Counts UAX #29 Extended Grapheme Clusters in `s` with zero heap allocation.
/// Uses an O(N) vectorized flat-ASCII fast path (`< 0x80` and no `\r`).
#[inline]
pub fn grapheme_len(s: &str) -> usize {
    if is_flat_ascii(s) {
        s.len()
    } else {
        GraphemeIndices::new(s).count()
    }
}

/// Returns the byte range `(start, end)` of the `idx`-th UAX #29 Extended
/// Grapheme Cluster in `s`.
#[inline]
pub fn grapheme_at_bytes(s: &str, idx: usize) -> Option<(usize, usize)> {
    if is_flat_ascii(s) {
        if idx < s.len() {
            Some((idx, idx + 1))
        } else {
            None
        }
    } else {
        GraphemeIndices::new(s)
            .nth(idx)
            .map(|(off, g)| (off, off + g.len()))
    }
}

/// Returns the byte range `(start, end)` covering `[start..end)` UAX #29
/// Extended Grapheme Cluster indices in `s`.
#[inline]
pub fn grapheme_slice_bytes(s: &str, start: usize, end: usize) -> (usize, usize) {
    if start >= end {
        return (0, 0);
    }
    if is_flat_ascii(s) {
        let lo = start.min(s.len());
        let hi = end.min(s.len());
        return if lo >= hi { (0, 0) } else { (lo, hi) };
    }
    let mut byte_start = s.len();
    let mut byte_end = s.len();
    let mut found_start = false;
    for (gi, (boff, g)) in GraphemeIndices::new(s).enumerate() {
        if gi == start {
            byte_start = boff;
            found_start = true;
        }
        if gi + 1 == end {
            byte_end = boff + g.len();
            break;
        }
    }
    if !found_start || byte_start >= byte_end {
        (0, 0)
    } else {
        (byte_start, byte_end)
    }
}

/// Finds the first occurrence of `needle` inside `hay` aligned on UAX #29
/// Extended Grapheme Cluster boundaries, returning its 0-based grapheme index.
///
/// On flat ASCII (`< 0x80` and no `\r`), delegates directly to Rust's SIMD
/// `str::find`. On non-ASCII or CRLF inputs, uses Two-Way search with persistent
/// monotonic `GraphemeIndices` cursors so start and end cluster boundaries are
/// verified without quadratic rescanning (for example, searching `"e"` inside
/// `"e\u{0301}"` returns `None`).
pub fn grapheme_index_of(hay: &str, needle: &str) -> Option<usize> {
    grapheme_index_of_from_inner(hay, needle, 0, None)
        .expect("unbounded search cannot hit step budget")
}

/// Error returned when a budgeted grapheme or byte search exhausts its step budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GraphemeBudgetExceeded;

impl core::fmt::Display for GraphemeBudgetExceeded {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("grapheme search step budget exceeded")
    }
}

/// Same as [`grapheme_index_of`], charging `step_budget` (1 step per 64 bytes
/// scanned) on repeated unaligned candidates so adversarial periodic inputs
/// cannot bypass VM step budgets.
pub fn grapheme_index_of_budgeted(
    hay: &str,
    needle: &str,
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    grapheme_index_of_from_inner(hay, needle, 0, Some(step_budget))
}

/// Finds the first occurrence of `needle` inside `hay` starting at or after the
/// 0-based grapheme index `from_gi`, aligned on UAX #29 Extended Grapheme
/// Cluster boundaries. Returns `None` if `from_gi > grapheme_len(hay)` or no
/// match exists at `>= from_gi`.
pub fn grapheme_index_of_from(hay: &str, needle: &str, from_gi: usize) -> Option<usize> {
    grapheme_index_of_from_inner(hay, needle, from_gi, None)
        .expect("unbounded search cannot hit step budget")
}

/// Same as [`grapheme_index_of_from`], charging `step_budget` (1 step per 64
/// bytes scanned).
pub fn grapheme_index_of_from_budgeted(
    hay: &str,
    needle: &str,
    from_gi: usize,
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    grapheme_index_of_from_inner(hay, needle, from_gi, Some(step_budget))
}

/// Finds the last occurrence of `needle` inside `hay` aligned on UAX #29
/// Extended Grapheme Cluster boundaries, returning its 0-based grapheme index
/// (or `Some(grapheme_len(hay))` when `needle` is empty).
pub fn grapheme_last_index_of(hay: &str, needle: &str) -> Option<usize> {
    grapheme_last_index_of_inner(hay, needle, None, None)
        .expect("unbounded search cannot hit step budget")
}

/// Same as [`grapheme_last_index_of`], charging `step_budget` (1 step per 64
/// bytes scanned) so adversarial inputs cannot bypass VM step budgets.
pub fn grapheme_last_index_of_budgeted(
    hay: &str,
    needle: &str,
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    grapheme_last_index_of_inner(hay, needle, None, Some(step_budget))
}

/// Finds the last occurrence of `needle` inside `hay` starting at or before the
/// 0-based grapheme index `max_gi`, aligned on UAX #29 Extended Grapheme
/// Cluster boundaries. Returns `None` if `max_gi > grapheme_len(hay)` or no
/// match exists at `<= max_gi`.
pub fn grapheme_last_index_of_from(hay: &str, needle: &str, max_gi: usize) -> Option<usize> {
    grapheme_last_index_of_inner(hay, needle, Some(max_gi), None)
        .expect("unbounded search cannot hit step budget")
}

/// Same as [`grapheme_last_index_of_from`], charging `step_budget` (1 step per
/// 64 bytes scanned).
pub fn grapheme_last_index_of_from_budgeted(
    hay: &str,
    needle: &str,
    max_gi: usize,
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    grapheme_last_index_of_inner(hay, needle, Some(max_gi), Some(step_budget))
}

/// Budget-metered O(N + M) Two-Way byte-slice forward search returning the
/// first index where `needle` occurs in `hay` (`Some(0)` if `needle` is empty).
pub fn find_bytes_budgeted(
    hay: &[u8],
    needle: &[u8],
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    if needle.is_empty() {
        return Ok(Some(0));
    }
    if needle.len() > hay.len() {
        return Ok(None);
    }
    let mut scanned_bytes = 0usize;
    let mut budget_opt = Some(step_budget);
    if needle.len() == 1 {
        let target = needle[0];
        let mut offset = 0usize;
        for chunk in hay.chunks(64) {
            debit_grapheme_bytes(&mut scanned_bytes, chunk.len(), &mut budget_opt)?;
            if let Some(rel) = chunk.iter().position(|&b| b == target) {
                return Ok(Some(offset + rel));
            }
            offset += chunk.len();
        }
        return Ok(None);
    }
    debit_grapheme_bytes(
        &mut scanned_bytes,
        needle.len().saturating_mul(2),
        &mut budget_opt,
    )?;
    let mut searcher = TwoWaySearcher::new(needle);
    searcher.next_match_budgeted(hay, &mut scanned_bytes, &mut budget_opt)
}

/// Budget-metered O(N + M) reverse Two-Way byte-slice search returning the
/// last index where `needle` occurs in `hay` (`Some(hay.len())` if `needle` is
/// empty).
pub fn rfind_bytes_budgeted(
    hay: &[u8],
    needle: &[u8],
    step_budget: &mut usize,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    let n = hay.len();
    let m = needle.len();
    if m == 0 {
        return Ok(Some(n));
    }
    if m > n {
        return Ok(None);
    }
    let mut scanned_bytes = 0usize;
    let mut budget_opt = Some(step_budget);
    if m == 1 {
        let target = needle[0];
        let mut end = n;
        for chunk in hay.rchunks(64) {
            debit_grapheme_bytes(&mut scanned_bytes, chunk.len(), &mut budget_opt)?;
            let start = end - chunk.len();
            if let Some(rel) = chunk.iter().rposition(|&b| b == target) {
                return Ok(Some(start + rel));
            }
            end = start;
        }
        return Ok(None);
    }
    debit_grapheme_bytes(&mut scanned_bytes, m.saturating_mul(2), &mut budget_opt)?;
    let (ms1, p1) = two_way_maximal_suffix_rev(needle, false);
    let (ms2, p2) = two_way_maximal_suffix_rev(needle, true);
    let (crit_pos, p) = if ms1 >= ms2 { (ms1, p1) } else { (ms2, p2) };
    let overlap = crit_pos.min(m.saturating_sub(p));
    let is_periodic =
        p <= m && (0..overlap).all(|t| needle[m - 1 - t] == needle[m - 1 - (p + t)]);
    let period = if is_periodic {
        p
    } else {
        crit_pos.max(m - crit_pos) + 1
    };

    let mut pos = 0usize;
    while pos + m <= n {
        let mut i = crit_pos;
        while i < m && needle[m - 1 - i] == hay[n - 1 - (pos + i)] {
            i += 1;
        }
        debit_grapheme_bytes(
            &mut scanned_bytes,
            i.saturating_sub(crit_pos).saturating_add(1),
            &mut budget_opt,
        )?;
        if i < m {
            pos += i - crit_pos + 1;
            continue;
        }
        let mut j = crit_pos;
        while j > 0 && needle[m - 1 - (j - 1)] == hay[n - 1 - (pos + j - 1)] {
            j -= 1;
        }
        debit_grapheme_bytes(
            &mut scanned_bytes,
            crit_pos.saturating_sub(j).saturating_add(1),
            &mut budget_opt,
        )?;
        if j == 0 {
            return Ok(Some(n - m - pos));
        }
        pos += period;
    }
    Ok(None)
}

/// Computes `(ms, p)` on the byte-reversed `needle` for reverse Two-Way search.
fn two_way_maximal_suffix_rev(needle: &[u8], reverse: bool) -> (usize, usize) {
    let m = needle.len();
    let mut ms: usize = usize::MAX;
    let mut j: usize = 0;
    let mut k: usize = 1;
    let mut p: usize = 1;
    while j + k < m {
        let a = needle[m - 1 - (j + k)];
        let b = needle[m - 1 - ms.wrapping_add(k)];
        let lt = if reverse { a > b } else { a < b };
        if lt {
            j += k;
            k = 1;
            p = j.wrapping_sub(ms);
        } else if a == b {
            if k != p {
                k += 1;
            } else {
                j += p;
                k = 1;
            }
        } else {
            ms = j;
            j = ms.wrapping_add(1);
            k = 1;
            p = 1;
        }
    }
    (ms.wrapping_add(1), p)
}

/// Computes `(ms, p)` where `ms` is the start index of the lexicographically
/// maximal suffix of `needle` (under `>` when `reverse == false`, or `<` when
/// `reverse == true`) and `p` is the minimal period of `needle[ms..]`.
fn two_way_maximal_suffix(needle: &[u8], reverse: bool) -> (usize, usize) {
    let mut ms: usize = usize::MAX;
    let mut j: usize = 0;
    let mut k: usize = 1;
    let mut p: usize = 1;
    while j + k < needle.len() {
        let a = needle[j + k];
        let b = needle[ms.wrapping_add(k)];
        let lt = if reverse { a > b } else { a < b };
        if lt {
            j += k;
            k = 1;
            p = j.wrapping_sub(ms);
        } else if a == b {
            if k != p {
                k += 1;
            } else {
                j += p;
                k = 1;
            }
        } else {
            ms = j;
            j = ms.wrapping_add(1);
            k = 1;
            p = 1;
        }
    }
    (ms.wrapping_add(1), p)
}

/// Persistent O(1)-extra-space Crochemore-Perrin Two-Way overlapping substring
/// matcher preserving `(crit_pos, period, memory)` state across rejected
/// grapheme-boundary candidates for guaranteed O(hay.len() + needle.len())
/// byte comparisons on all inputs (including periodic and Zalgo strings).
struct TwoWaySearcher<'a> {
    needle: &'a [u8],
    crit_pos: usize,
    period: usize,
    is_periodic: bool,
    pos: usize,
    memory: usize,
}

impl<'a> TwoWaySearcher<'a> {
    fn new(needle: &'a [u8]) -> Self {
        debug_assert!(!needle.is_empty());
        let (ms1, p1) = two_way_maximal_suffix(needle, false);
        let (ms2, p2) = two_way_maximal_suffix(needle, true);
        let (crit_pos, p) = if ms1 >= ms2 { (ms1, p1) } else { (ms2, p2) };
        let m = needle.len();
        let overlap = crit_pos.min(m.saturating_sub(p));
        let is_periodic = p <= m && needle[..overlap] == needle[p..p + overlap];
        let period = if is_periodic {
            p
        } else {
            crit_pos.max(m - crit_pos) + 1
        };
        Self {
            needle,
            crit_pos,
            period,
            is_periodic,
            pos: 0,
            memory: 0,
        }
    }

    /// Advances the search position toward `min_pos` while preserving the
    /// amortized O(hay.len() + needle.len()) comparison bound.
    fn advance_to(&mut self, min_pos: usize) {
        if min_pos <= self.pos {
            return;
        }
        let delta = min_pos - self.pos;
        if self.is_periodic && delta % self.period == 0 && delta <= self.memory {
            self.pos = min_pos;
            self.memory -= delta;
        } else if delta >= self.needle.len() {
            self.pos = min_pos;
            self.memory = 0;
        }
    }

    fn next_match_budgeted(
        &mut self,
        hay: &[u8],
        scanned_bytes: &mut usize,
        step_budget: &mut Option<&mut usize>,
    ) -> Result<Option<usize>, GraphemeBudgetExceeded> {
        let m = self.needle.len();
        while self.pos + m <= hay.len() {
            let start_i = if self.is_periodic {
                self.crit_pos.max(self.memory)
            } else {
                self.crit_pos
            };
            let mut i = start_i;
            while i < m && self.needle[i] == hay[self.pos + i] {
                i += 1;
            }
            debit_grapheme_bytes(
                scanned_bytes,
                i.saturating_sub(start_i).saturating_add(1),
                step_budget,
            )?;
            if i < m {
                self.pos += i - self.crit_pos + 1;
                self.memory = 0;
                continue;
            }
            let stop_j = if self.is_periodic { self.memory } else { 0 };
            let mut j = self.crit_pos;
            while j > stop_j && self.needle[j - 1] == hay[self.pos + j - 1] {
                j -= 1;
            }
            debit_grapheme_bytes(
                scanned_bytes,
                self.crit_pos.saturating_sub(j).saturating_add(1),
                step_budget,
            )?;
            if j <= stop_j {
                let matched_at = self.pos;
                self.pos += self.period;
                self.memory = if self.is_periodic {
                    m.saturating_sub(self.period)
                } else {
                    0
                };
                return Ok(Some(matched_at));
            }
            self.pos += self.period;
            self.memory = 0;
        }
        Ok(None)
    }
}

fn is_flat_ascii_budgeted(
    s: &str,
    scanned_bytes: &mut usize,
    step_budget: &mut Option<&mut usize>,
) -> Result<bool, GraphemeBudgetExceeded> {
    if step_budget.is_none() {
        return Ok(is_flat_ascii(s));
    }
    for chunk in s.as_bytes().chunks(64) {
        debit_grapheme_bytes(scanned_bytes, chunk.len(), step_budget)?;
        if !chunk.iter().all(|&b| b < 0x80 && b != b'\r') {
            return Ok(false);
        }
    }
    Ok(true)
}

fn grapheme_index_of_from_inner(
    hay: &str,
    needle: &str,
    from_gi: usize,
    mut step_budget: Option<&mut usize>,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    // Every Extended Grapheme Cluster occupies at least 1 UTF-8 byte, so
    // `from_gi > hay.len()` is guaranteed out of bounds in O(1).
    if from_gi > hay.len() {
        return Ok(None);
    }
    if needle.is_empty() && from_gi == 0 {
        return Ok(Some(0));
    }
    if needle.len() > hay.len() {
        return Ok(None);
    }
    let mut scanned_bytes = 0usize;
    if is_flat_ascii_budgeted(hay, &mut scanned_bytes, &mut step_budget)?
        && (needle.is_empty()
            || is_flat_ascii_budgeted(needle, &mut scanned_bytes, &mut step_budget)?)
    {
        if needle.is_empty() {
            return Ok(Some(from_gi));
        }
        return Ok(hay[from_gi..].find(needle).map(|rel| from_gi + rel));
    }

    let mut start_pos = 0usize;
    let mut start_gi = 0usize;
    while start_gi < from_gi {
        match next_grapheme_end_up_to_opt_budgeted(
            hay,
            start_pos,
            None,
            &mut scanned_bytes,
            &mut step_budget,
        )? {
            GraphemeStep::End(next) => {
                start_pos = next;
                start_gi += 1;
            }
            GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(None),
        }
    }
    if needle.is_empty() {
        return Ok(Some(from_gi));
    }
    if needle.len() > hay.len().saturating_sub(start_pos) {
        return Ok(None);
    }

    debit_grapheme_bytes(
        &mut scanned_bytes,
        needle.len().saturating_mul(2),
        &mut step_budget,
    )?;
    let mut searcher = TwoWaySearcher::new(needle.as_bytes());

    let base_pos = start_pos;
    let hay_tail = &hay.as_bytes()[base_pos..];
    let mut end_pos = start_pos;
    let mut min_start = start_pos;

    while let Some(rel_start) =
        searcher.next_match_budgeted(hay_tail, &mut scanned_bytes, &mut step_budget)?
    {
        let match_start = base_pos + rel_start;
        if match_start < min_start {
            continue;
        }
        let match_end = match_start + needle.len();

        while start_pos < match_start {
            match next_grapheme_end_up_to_opt_budgeted(
                hay,
                start_pos,
                None,
                &mut scanned_bytes,
                &mut step_budget,
            )? {
                GraphemeStep::End(next) => {
                    start_pos = next;
                    start_gi += 1;
                }
                GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(None),
            }
        }
        if start_pos == match_start {
            let end_aligned = if match_end == hay.len() {
                true
            } else {
                if end_pos < start_pos {
                    end_pos = start_pos;
                }
                while end_pos < match_end {
                    match next_grapheme_end_up_to_opt_budgeted(
                        hay,
                        end_pos,
                        None,
                        &mut scanned_bytes,
                        &mut step_budget,
                    )? {
                        GraphemeStep::End(next) => end_pos = next,
                        GraphemeStep::CrossedLimit | GraphemeStep::Eof => break,
                    }
                }
                end_pos == match_end
            };
            if end_aligned {
                return Ok(Some(start_gi));
            }
            match next_grapheme_end_up_to_opt_budgeted(
                hay,
                start_pos,
                None,
                &mut scanned_bytes,
                &mut step_budget,
            )? {
                GraphemeStep::End(next) => {
                    start_pos = next;
                    start_gi += 1;
                }
                GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(None),
            }
        }

        if start_pos >= hay.len() {
            return Ok(None);
        }
        min_start = start_pos;
        searcher.advance_to(min_start - base_pos);
    }
    Ok(None)
}

fn grapheme_last_index_of_inner(
    hay: &str,
    needle: &str,
    max_gi: Option<usize>,
    mut step_budget: Option<&mut usize>,
) -> Result<Option<usize>, GraphemeBudgetExceeded> {
    if let Some(limit) = max_gi {
        if limit > hay.len() {
            return Ok(None);
        }
    }
    let mut scanned_bytes = 0usize;
    if needle.is_empty() {
        if is_flat_ascii_budgeted(hay, &mut scanned_bytes, &mut step_budget)? {
            return Ok(Some(max_gi.unwrap_or(hay.len())));
        }
        let mut pos = 0usize;
        let mut count = 0usize;
        while pos < hay.len() {
            if max_gi == Some(count) {
                return Ok(Some(count));
            }
            match next_grapheme_end_up_to_opt_budgeted(
                hay,
                pos,
                None,
                &mut scanned_bytes,
                &mut step_budget,
            )? {
                GraphemeStep::End(next) => {
                    pos = next;
                    count += 1;
                }
                GraphemeStep::CrossedLimit | GraphemeStep::Eof => break,
            }
        }
        return match max_gi {
            Some(limit) if limit > count => Ok(None),
            Some(limit) => Ok(Some(limit)),
            None => Ok(Some(count)),
        };
    }
    if needle.len() > hay.len() {
        return Ok(None);
    }
    if is_flat_ascii_budgeted(hay, &mut scanned_bytes, &mut step_budget)?
        && is_flat_ascii_budgeted(needle, &mut scanned_bytes, &mut step_budget)?
    {
        let hay_window = match max_gi {
            Some(limit) => &hay[..hay.len().min(limit.saturating_add(needle.len()))],
            None => hay,
        };
        return Ok(hay_window.rfind(needle));
    }

    debit_grapheme_bytes(
        &mut scanned_bytes,
        needle.len().saturating_mul(2),
        &mut step_budget,
    )?;
    let mut searcher = TwoWaySearcher::new(needle.as_bytes());

    let mut start_pos = 0usize;
    let mut start_gi = 0usize;
    let mut end_pos = 0usize;
    let mut min_start = 0usize;
    let mut last_match: Option<usize> = None;

    while let Some(match_start) =
        searcher.next_match_budgeted(hay.as_bytes(), &mut scanned_bytes, &mut step_budget)?
    {
        if match_start < min_start {
            continue;
        }
        let match_end = match_start + needle.len();

        while start_pos < match_start {
            if max_gi.is_some_and(|limit| start_gi > limit) {
                break;
            }
            match next_grapheme_end_up_to_opt_budgeted(
                hay,
                start_pos,
                None,
                &mut scanned_bytes,
                &mut step_budget,
            )? {
                GraphemeStep::End(next) => {
                    start_pos = next;
                    start_gi += 1;
                }
                GraphemeStep::CrossedLimit | GraphemeStep::Eof => break,
            }
        }
        if max_gi.is_some_and(|limit| start_gi > limit) {
            break;
        }
        if start_pos == match_start {
            let end_aligned = if match_end == hay.len() {
                true
            } else {
                if end_pos < start_pos {
                    end_pos = start_pos;
                }
                while end_pos < match_end {
                    match next_grapheme_end_up_to_opt_budgeted(
                        hay,
                        end_pos,
                        None,
                        &mut scanned_bytes,
                        &mut step_budget,
                    )? {
                        GraphemeStep::End(next) => end_pos = next,
                        GraphemeStep::CrossedLimit | GraphemeStep::Eof => break,
                    }
                }
                end_pos == match_end
            };
            if end_aligned {
                last_match = Some(start_gi);
            }
            match next_grapheme_end_up_to_opt_budgeted(
                hay,
                start_pos,
                None,
                &mut scanned_bytes,
                &mut step_budget,
            )? {
                GraphemeStep::End(next) => {
                    start_pos = next;
                    start_gi += 1;
                }
                GraphemeStep::CrossedLimit | GraphemeStep::Eof => break,
            }
        }

        if start_pos >= hay.len() {
            break;
        }
        min_start = start_pos;
        searcher.advance_to(min_start);
    }

    // If a match was recorded and `max_gi` is specified, verify that
    // `max_gi <= grapheme_len(hay)` before returning `Some`.
    if last_match.is_some() {
        if let Some(limit) = max_gi {
            while start_gi < limit {
                match next_grapheme_end_up_to_opt_budgeted(
                    hay,
                    start_pos,
                    None,
                    &mut scanned_bytes,
                    &mut step_budget,
                )? {
                    GraphemeStep::End(next) => {
                        start_pos = next;
                        start_gi += 1;
                    }
                    GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(None),
                }
            }
        }
    }
    Ok(last_match)
}

/// Returns the `idx`-th UAX #29 Extended Grapheme Cluster in `s`.
#[cfg(test)]
pub(super) fn grapheme_at(s: &str, idx: usize) -> Option<&str> {
    grapheme_at_bytes(s, idx).map(|(lo, hi)| &s[lo..hi])
}

/// Slices `s` by `[start..end)` UAX #29 Extended Grapheme Cluster indices.
#[cfg(test)]
pub(super) fn grapheme_slice(s: &str, start: usize, end: usize) -> &str {
    let (lo, hi) = grapheme_slice_bytes(s, start, end);
    &s[lo..hi]
}

/// East Asian Wide / Fullwidth Unicode ranges (UAX #11) for terminal cell width.
const WIDE_RANGES: &[(u32, u32)] = &[
    (0x1100, 0x115F),
    (0x2329, 0x232A),
    (0x2E80, 0x303E),
    (0x3040, 0xA4CF),
    (0xAC00, 0xD7A3),
    (0xF900, 0xFAFF),
    (0xFE10, 0xFE19),
    (0xFE30, 0xFE6F),
    (0xFF00, 0xFF60),
    (0xFFE0, 0xFFE6),
    (0x1B000, 0x1B001),
    (0x1F200, 0x1F251),
    (0x20000, 0x3FFFD),
];

/// Computes terminal display column width (wcwidth) of `s` across UAX #29
/// grapheme clusters, accounting for ANSI control stripping, zero-width
/// combining marks, East Asian Wide/Fullwidth characters, and wide Emoji.
pub fn display_width(s: &str) -> usize {
    let scrubbed;
    let clean: &str = if s.as_bytes().contains(&0x1B) {
        scrubbed = scrub_ansi(s);
        &scrubbed
    } else {
        s
    };
    let mut total = 0usize;
    for (_, cluster) in GraphemeIndices::new(clean) {
        let mut chars = cluster.chars();
        let Some(first) = chars.next() else {
            continue;
        };
        let cp = first as u32;
        if first.is_control()
            || in_ranges(cp, CONTROL_RANGES)
            || in_ranges(cp, EXTEND_RANGES)
            || cp == 0x200D
        {
            continue;
        }
        // Regional Indicator pair (flag), ZWJ emoji, explicit VS16 emoji presentation,
        // Extended_Pictographic emoji in SMP, or East Asian Wide / Fullwidth -> width 2.
        let has_vs16 = cluster.contains('\u{FE0F}');
        let has_vs15 = cluster.contains('\u{FE0E}');
        let is_flag = (0x1F1E6..=0x1F1FF).contains(&cp);
        let is_wide_emoji = !has_vs15
            && (has_vs16
                || is_flag
                || (cp >= 0x1F000 && is_extended_pictographic(first))
                || matches!(cp, 0x231A..=0x231B | 0x23E9..=0x23EC | 0x23F0 | 0x23F3 | 0x25FD..=0x25FE | 0x2614..=0x2615 | 0x2648..=0x2653 | 0x267F | 0x2693 | 0x26A1 | 0x26AA..=0x26AB | 0x26BD..=0x26BE | 0x26C4..=0x26C5 | 0x26CE | 0x26D4 | 0x26EA | 0x26F2..=0x26F3 | 0x26F5 | 0x26FA | 0x26FD | 0x2705 | 0x270A..=0x270B | 0x2728 | 0x274C | 0x274E | 0x2753..=0x2755 | 0x2757 | 0x2795..=0x2797 | 0x27B0 | 0x27BF | 0x2B1B..=0x2B1C | 0x2B50 | 0x2B55));
        if is_wide_emoji || in_ranges(cp, WIDE_RANGES) {
            total += 2;
        } else {
            total += 1;
        }
    }
    total
}

/// Complete Unicode 17.0 full case folding (`CaseFolding.txt` C+F), delegating
/// directly to [`kikkoscript_common::regex::FoldedChars`] so `str-fold-case`
/// and regex `:i` share a single zero-duplication table.
pub fn fold_case_unicode(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let folded = crate::regex::FoldedChars::of(ch);
        for &fc in folded.as_slice() {
            out.push(fc);
        }
    }
    out
}

/// Strips ANSI CSI (`ESC [ ...`), OSC (`ESC ] ... BEL/ST`), and 2-byte ASCII ESC
/// terminal escape sequences from `s`, preserving UTF-8 char boundaries cleanly
/// even when ESC is followed by multi-byte non-ASCII characters.
pub fn scrub_ansi(s: &str) -> String {
    let bytes = s.as_bytes();
    if !bytes.contains(&0x1B) {
        return String::from(s);
    }
    let mut out = String::with_capacity(s.len());
    let mut i = 0usize;
    let mut chunk_start = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0x1B {
            if i > chunk_start {
                out.push_str(&s[chunk_start..i]);
            }
            i += 1;
            if i < bytes.len() {
                match bytes[i] {
                    b'[' => {
                        // CSI: parameter bytes 0x30..=0x3F, intermediate 0x20..=0x2F, final 0x40..=0x7E
                        i += 1;
                        while i < bytes.len() && !(0x40..=0x7E).contains(&bytes[i]) {
                            i += 1;
                        }
                        if i < bytes.len() {
                            i += 1;
                        }
                    }
                    b']' => {
                        // OSC: terminated by BEL (0x07) or ST (`ESC \`)
                        i += 1;
                        while i < bytes.len() {
                            if bytes[i] == 0x07 {
                                i += 1;
                                break;
                            }
                            if bytes[i] == 0x1B && i + 1 < bytes.len() && bytes[i + 1] == b'\\' {
                                i += 2;
                                break;
                            }
                            i += 1;
                        }
                    }
                    0x20..=0x7E => {
                        // 2-byte printable ASCII ESC sequence (e.g. `ESC c`, `ESC M`).
                        i += 1;
                    }
                    _ => {
                        // Non-ASCII or control byte immediately after ESC: consume only
                        // the ESC byte itself so `i` stays on a valid UTF-8 boundary.
                    }
                }
            }
            chunk_start = i;
        } else {
            i += 1;
        }
    }
    if chunk_start < s.len() {
        out.push_str(&s[chunk_start..]);
    }
    out
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec};

    use super::{
        display_width, fold_case_unicode, grapheme_at, grapheme_len, grapheme_slice,
        is_extended_pictographic, scrub_ansi, split_graphemes,
    };

    #[test]
    fn uax29_rules_gb3_through_gb13() {
        // GB3 + GB4 + GB5: CRLF stays together; combining mark NEVER glues to LF.
        assert_eq!(split_graphemes("\r\n\u{0301}a"), vec!["\r\n", "\u{0301}", "a"]);
        assert_eq!(split_graphemes("a\n\u{0301}"), vec!["a", "\n", "\u{0301}"]);

        // GB6-GB8: Korean Hangul Jamo L + V + T composes into 1 cluster
        assert_eq!(split_graphemes("\u{1100}\u{1161}\u{11A8}"), vec!["\u{1100}\u{1161}\u{11A8}"]);
        // Precomposed LV + trailing T stays 1 cluster
        assert_eq!(split_graphemes("\u{AC00}\u{11A8}"), vec!["\u{AC00}\u{11A8}"]);

        // GB9 + GB9a: combining acute + spacing marks
        assert_eq!(split_graphemes("e\u{0301}"), vec!["e\u{0301}"]);

        // GB9c: Devanagari conjunct (ka + virama + ssa) is 1 grapheme cluster
        assert_eq!(split_graphemes("\u{0915}\u{094D}\u{0937}"), vec!["\u{0915}\u{094D}\u{0937}"]);

        // GB11: ZWJ joins Extended_Pictographic emoji, NEVER ASCII letters.
        assert_eq!(split_graphemes("a\u{200D}b"), vec!["a\u{200D}", "b"]);
        assert_eq!(split_graphemes("👨‍👩‍👧‍👦"), vec!["👨‍👩‍👧‍👦"]);
        assert_eq!(split_graphemes("👩🏽‍💻"), vec!["👩🏽‍💻"]);

        // GB12/GB13: Regional Indicator flag pairs + odd third flag
        assert_eq!(split_graphemes("🇺🇸🇯🇵🇺"), vec!["🇺🇸", "🇯🇵", "🇺"]);
    }

    #[test]
    fn grapheme_indices_width_casefold_and_ansi_helpers() {
        let s = "a\u{0301}👨‍👩‍👧‍👦🇺🇸z";
        assert_eq!(grapheme_len(s), 4);
        assert_eq!(grapheme_at(s, 0), Some("a\u{0301}"));
        assert_eq!(grapheme_at(s, 1), Some("👨‍👩‍👧‍👦"));
        assert_eq!(grapheme_at(s, 2), Some("🇺🇸"));
        assert_eq!(grapheme_at(s, 3), Some("z"));
        assert_eq!(grapheme_at(s, 4), None);
        assert_eq!(grapheme_slice(s, 1, 3), "👨‍👩‍👧‍👦🇺🇸");
        assert_eq!(grapheme_slice(s, 3, 2), "");

        // Regional Indicators U+1F1E6..=U+1F1FF are NOT Extended_Pictographic.
        assert!(!is_extended_pictographic('\u{1F1FA}'));
        assert!(!is_extended_pictographic('\u{1F1F8}'));
        assert!(is_extended_pictographic('🦀'));

        // Display width handles ASCII, combining marks, CJK, emoji, and ANSI escapes.
        assert_eq!(display_width("hello"), 5);
        assert_eq!(display_width("e\u{0301}"), 1);
        assert_eq!(display_width("日本"), 4);
        assert_eq!(display_width("👨‍👩‍👧‍👦"), 2);
        assert_eq!(display_width("\x1b[31mhi\x1b[0m"), 2);
        assert_eq!(scrub_ansi("\x1b[1;32mok\x1b[0m\x1b]0;title\x07."), "ok.");

        // Full Unicode 17.0 case folding (`CaseFolding.txt` C+F)
        assert_eq!(fold_case_unicode("Straße"), "strasse");
        assert_eq!(fold_case_unicode("ﬁle"), "file");
        assert_eq!(fold_case_unicode("ὈΔΥΣΣΕΎΣ"), "ὀδυσσεύσ");
        assert_eq!(fold_case_unicode("\u{0345}\u{017F}\u{00B5}\u{212A}"), "\u{03B9}s\u{03BC}k");
        assert_eq!(fold_case_unicode("\u{1E96}\u{1F82}\u{1FB7}"), "h\u{0331}\u{1F02}\u{03B9}\u{03B1}\u{0342}\u{03B9}");
        assert_eq!(fold_case_unicode("\u{13A0}\u{AB70}\u{13FD}"), "\u{13A0}\u{13A0}\u{13F5}");
        assert_eq!(fold_case_unicode("\u{1C80}"), "\u{0432}");
    }

    #[test]
    fn h1_scrub_ansi_non_ascii_boundaries_and_m2_linear_grapheme_index_of() {
        use super::grapheme_index_of;

        // H1: ESC followed by multi-byte UTF-8 or stacked ESC never panics on char boundaries.
        assert_eq!(scrub_ansi("\x1Bé"), "é");
        assert_eq!(display_width("\x1Bé"), 1);
        assert_eq!(scrub_ansi("\x1B🎉\x1B[31mhi"), "🎉hi");
        assert_eq!(display_width("\x1B🎉\x1B[31mhi"), 4);
        assert_eq!(scrub_ansi("\x1B\x1B[31mhi"), "hi");
        assert_eq!(scrub_ansi("\x1B\x00a"), "\x00a");
        assert_eq!(scrub_ansi("\x1B"), "");
        assert_eq!(scrub_ansi("plain text"), "plain text");

        // M2: grapheme boundary edge cases + non-quadratic scan on non-ASCII prefix.
        assert_eq!(grapheme_index_of("e\u{0301}", "e"), None);
        assert_eq!(grapheme_index_of("e\u{0301}e", "e"), Some(1));
        assert_eq!(grapheme_index_of("\r\n", "\r"), None);
        assert_eq!(grapheme_index_of("\r\n", "\n"), None);
        assert_eq!(grapheme_index_of("\r\n\r", "\r"), Some(1));
        assert_eq!(grapheme_index_of("a\u{0301}b\u{0301}cd", "cd"), Some(2));

        let mut hay = String::from("é");
        hay.push_str(&"a".repeat(50_000));
        let mut needle = "a".repeat(25_000);
        needle.push('b');
        assert_eq!(grapheme_index_of(&hay, &needle), None);
    }

    #[test]
    fn r2_h3_h4_two_way_grapheme_index_of_and_budgeted_cluster_stepping() {
        use alloc::vec::Vec;
        use super::{
            grapheme_index_of, grapheme_index_of_budgeted, next_grapheme_end_budgeted,
            next_grapheme_end_up_to_budgeted, GraphemeBudgetExceeded, GraphemeIndices,
            GraphemeStep, TwoWaySearcher,
        };

        // `next_grapheme_end_up_to_budgeted` stops in O(1) as soon as a
        // huge Zalgo cluster crosses past `stop_after`, while unbounded stepping
        // charges 1 step per 64 bytes inside the single cluster.
        let mut zalgo = String::from("a");
        for _ in 0..50_000 {
            zalgo.push('\u{0301}');
        }
        let mut fwd = 0usize;
        let mut small_budget = 10usize;
        let step_early =
            next_grapheme_end_up_to_budgeted(&zalgo, 0, Some(1), &mut fwd, &mut small_budget)
                .expect("early-stop must not exhaust budget");
        assert_eq!(step_early, GraphemeStep::CrossedLimit);
        assert_eq!(small_budget, 10);

        let mut fwd2 = 0usize;
        let mut tiny_budget = 20usize;
        let err = next_grapheme_end_budgeted(&zalgo, 0, &mut fwd2, &mut tiny_budget)
            .expect_err("50k Zalgo cluster must debit 1 step per 64 bytes");
        assert_eq!(err, GraphemeBudgetExceeded);
        assert_eq!(tiny_budget, 0);

        // Zalgo (`"a" + "\u{0301}".repeat(50_000)` / `"\u{0301}".repeat(25_000)`)
        // finishes in linear O(N) steps without quadratic backtracking.
        let zalgo_needle = "\u{0301}".repeat(25_000);
        let mut z_budget = 10_000usize;
        assert_eq!(
            grapheme_index_of_budgeted(&zalgo, &zalgo_needle, &mut z_budget),
            Ok(None)
        );
        assert!(z_budget > 0);

        // Periodic combining (`"a\u{0301}".repeat(25_000)` / `"a\u{0301}".repeat(12_500) + "a"`)
        // finishes in strictly linear O(N) steps via persistent Two-Way state.
        let periodic_hay = "a\u{0301}".repeat(25_000);
        let mut periodic_needle = "a\u{0301}".repeat(12_500);
        periodic_needle.push('a');
        let mut p_budget = 15_000usize;
        assert_eq!(
            grapheme_index_of_budgeted(&periodic_hay, &periodic_needle, &mut p_budget),
            Ok(None)
        );
        assert!(p_budget > 0);

        // Regional Indicator pairs: cluster width is 8 bytes while byte period
        // is 4 bytes; must stay O(N) on both non-matching even hay and matching odd hay.
        let ri_hay_even = "\u{1F1E6}".repeat(10_000);
        let ri_needle = "\u{1F1E6}".repeat(5_001);
        let mut ri_budget = 15_000usize;
        assert_eq!(
            grapheme_index_of_budgeted(&ri_hay_even, &ri_needle, &mut ri_budget),
            Ok(None)
        );
        assert!(ri_budget > 0);
        let ri_hay_odd = "\u{1F1E6}".repeat(10_001);
        let mut ri_odd_budget = 15_000usize;
        assert_eq!(
            grapheme_index_of_budgeted(&ri_hay_odd, &ri_needle, &mut ri_odd_budget),
            Ok(Some(2_500))
        );
        let ri_even = "\u{1F1E6}".repeat(5_000);
        assert_eq!(grapheme_index_of(&ri_hay_odd, &ri_even), Some(0));

        // Exhaustive Two-Way overlapping match equivalence over all ternary strings
        // of lengths 1..=6 against overlapping periodic and pseudo-random haystacks.
        let alphabet = *b"abc";
        let hays: &[&[u8]] = &[
            b"ababababaabaaabaaabcbcabacabaabbabaa",
            b"aaaaaaaaaaaaaaaa",
            b"abcabcabcabcaabc",
            b"cbaabccbaabcaabac",
        ];
        for len in 1..=6usize {
            let total = 3usize.pow(len as u32);
            let mut needle = Vec::with_capacity(len);
            for mut code in 0..total {
                needle.clear();
                for _ in 0..len {
                    needle.push(alphabet[code % 3]);
                    code /= 3;
                }
                for &hay in hays {
                    let expected: Vec<usize> = (0..=hay.len().saturating_sub(len))
                        .filter(|&i| &hay[i..i + len] == needle.as_slice())
                        .collect();
                    let mut searcher = TwoWaySearcher::new(&needle);
                    let mut scanned = 0usize;
                    let mut no_budget: Option<&mut usize> = None;
                    let mut actual = Vec::new();
                    while let Some(pos) = searcher
                        .next_match_budgeted(hay, &mut scanned, &mut no_budget)
                        .unwrap()
                    {
                        actual.push(pos);
                    }
                    assert_eq!(
                        actual, expected,
                        "TwoWaySearcher diverged for needle {:?} in {:?}",
                        needle, hay
                    );
                }
            }
        }

        // Reference grapheme-boundary search equivalence across tricky Unicode edge cases.
        let naive_grapheme_index_of = |hay: &str, needle: &str| -> Option<usize> {
            if needle.is_empty() {
                return Some(0);
            }
            let clusters: Vec<(usize, &str)> = GraphemeIndices::new(hay).collect();
            let ends: Vec<usize> = clusters.iter().map(|(s, g)| s + g.len()).collect();
            for (gi, &(start, _)) in clusters.iter().enumerate() {
                if hay[start..].starts_with(needle) {
                    let end = start + needle.len();
                    if end == hay.len() || ends.binary_search(&end).is_ok() {
                        return Some(gi);
                    }
                }
            }
            None
        };

        let edge_hays = [
            "a\u{0301}a\u{0301}a",
            "\r\n\r\n\r",
            "\u{1F1FA}\u{1F1F8}\u{1F1FA}\u{1F1F8}\u{1F1FA}",
            "👨\u{200D}👩\u{200D}👧x👨\u{200D}👩",
            "가\u{11A8}가a\u{0301}\u{0302}a\u{0301}",
        ];
        let edge_needles = [
            "a",
            "a\u{0301}",
            "a\u{0301}a",
            "\u{0301}",
            "\r",
            "\n",
            "\r\n",
            "\r\n\r",
            "\u{1F1FA}",
            "\u{1F1FA}\u{1F1F8}",
            "\u{1F1F8}\u{1F1FA}",
            "👨",
            "👨\u{200D}👩",
            "가",
            "가\u{11A8}",
            "x",
        ];
        for hay in edge_hays {
            for needle in edge_needles {
                assert_eq!(
                    grapheme_index_of(hay, needle),
                    naive_grapheme_index_of(hay, needle),
                    "grapheme_index_of mismatch for hay={:?} needle={:?}",
                    hay,
                    needle
                );
            }
        }
    }

    #[test]
    fn r3_m3_grapheme_index_of_budgeted_meters_flat_ascii_inputs() {
        use super::{grapheme_index_of_budgeted, GraphemeBudgetExceeded};

        let huge_ascii = "a".repeat(10_000_000);
        let mut tiny_budget = 1usize;
        assert_eq!(
            grapheme_index_of_budgeted(&huge_ascii, "b", &mut tiny_budget),
            Err(GraphemeBudgetExceeded)
        );
        assert_eq!(tiny_budget, 0);

        let mut small_budget = 10usize;
        assert_eq!(
            grapheme_index_of_budgeted("hello world", "world", &mut small_budget),
            Ok(Some(6))
        );
    }

    #[test]
    fn r4_l1_grapheme_index_of_budgeted_debits_before_two_way_searcher() {
        use super::{grapheme_index_of_budgeted, GraphemeBudgetExceeded};

        let mut huge = alloc::string::String::with_capacity(10_000_004);
        huge.push('\u{00E9}');
        for _ in 0..10_000_000 {
            huge.push('a');
        }
        let mut tiny_budget = 1usize;
        assert_eq!(
            grapheme_index_of_budgeted(&huge, &huge, &mut tiny_budget),
            Err(GraphemeBudgetExceeded)
        );
        assert_eq!(tiny_budget, 0);
    }

    #[test]
    fn wave12d_p3_grapheme_last_index_of_oracle_and_budgeting() {
        use alloc::vec::Vec;
        use super::{
            grapheme_last_index_of, grapheme_last_index_of_budgeted, grapheme_len,
            GraphemeBudgetExceeded, GraphemeIndices,
        };

        let naive_last = |hay: &str, needle: &str| -> Option<usize> {
            if needle.is_empty() {
                return Some(grapheme_len(hay));
            }
            let clusters: Vec<(usize, &str)> = GraphemeIndices::new(hay).collect();
            let ends: Vec<usize> = clusters.iter().map(|(s, g)| s + g.len()).collect();
            let mut found = None;
            for (gi, &(start, _)) in clusters.iter().enumerate() {
                if hay[start..].starts_with(needle) {
                    let end = start + needle.len();
                    if end == hay.len() || ends.binary_search(&end).is_ok() {
                        found = Some(gi);
                    }
                }
            }
            found
        };

        let hays = [
            "",
            "abcabc",
            "aaaa",
            "e\u{0301}e\u{0301}",
            "ee\u{0301}",
            "e\u{0301}e",
            "a\u{0301}a\u{0301}a",
            "\r\n\r\n\r",
            "\u{1F1FA}\u{1F1F8}\u{1F1FA}\u{1F1F8}\u{1F1FA}",
            "👨\u{200D}👩\u{200D}👧x👨\u{200D}👩",
            "가\u{11A8}가a\u{0301}\u{0302}a\u{0301}",
        ];
        let needles = [
            "",
            "a",
            "aa",
            "abc",
            "e",
            "e\u{0301}",
            "a\u{0301}",
            "a\u{0301}a",
            "\u{0301}",
            "\r",
            "\n",
            "\r\n",
            "\r\n\r",
            "\u{1F1FA}",
            "\u{1F1FA}\u{1F1F8}",
            "\u{1F1F8}\u{1F1FA}",
            "👨",
            "👨\u{200D}👩",
            "가",
            "가\u{11A8}",
            "x",
            "missing",
        ];
        for hay in hays {
            for needle in needles {
                assert_eq!(
                    grapheme_last_index_of(hay, needle),
                    naive_last(hay, needle),
                    "grapheme_last_index_of mismatch for hay={:?} needle={:?}",
                    hay,
                    needle
                );
            }
        }

        // Budget enforcement for empty needle, flat ASCII, and non-ASCII pre-charge.
        let huge_ascii = "a".repeat(200_000);
        let mut b1 = 1usize;
        assert_eq!(
            grapheme_last_index_of_budgeted(&huge_ascii, "", &mut b1),
            Err(GraphemeBudgetExceeded)
        );
        let mut b2 = 1usize;
        assert_eq!(
            grapheme_last_index_of_budgeted(&huge_ascii, "b", &mut b2),
            Err(GraphemeBudgetExceeded)
        );
        let mut huge_uni = String::with_capacity(200_004);
        huge_uni.push('\u{00E9}');
        for _ in 0..200_000 {
            huge_uni.push('a');
        }
        let mut b3 = 1usize;
        assert_eq!(
            grapheme_last_index_of_budgeted(&huge_uni, &huge_uni, &mut b3),
            Err(GraphemeBudgetExceeded)
        );
        let mut b4 = 1usize;
        assert_eq!(
            grapheme_last_index_of_budgeted(&huge_uni, "", &mut b4),
            Err(GraphemeBudgetExceeded)
        );
    }

    #[test]
    fn wave13a_bytes_and_grapheme_index_of_from_oracles() {
        use alloc::vec::Vec;
        use super::{
            find_bytes_budgeted, grapheme_index_of_from, grapheme_index_of_from_budgeted,
            grapheme_last_index_of_from, grapheme_last_index_of_from_budgeted, grapheme_len,
            rfind_bytes_budgeted, GraphemeBudgetExceeded, GraphemeIndices,
        };

        // Exhaustive oracle for `find_bytes_budgeted` and `rfind_bytes_budgeted`
        // over ternary needles of length 0..=6.
        let alphabet = *b"abc";
        let hays: &[&[u8]] = &[
            b"",
            b"a",
            b"ababababaabaaabaaabcbcabacabaabbabaa",
            b"aaaaaaaaaaaaaaaa",
            b"abcabcabcabcaabc",
            b"cbaabccbaabcaabac",
        ];
        for &hay in hays {
            let mut budget = 10_000usize;
            assert_eq!(find_bytes_budgeted(hay, b"", &mut budget), Ok(Some(0)));
            assert_eq!(
                rfind_bytes_budgeted(hay, b"", &mut budget),
                Ok(Some(hay.len()))
            );
        }
        for len in 1..=6usize {
            let total = 3usize.pow(len as u32);
            let mut needle = Vec::with_capacity(len);
            for mut code in 0..total {
                needle.clear();
                for _ in 0..len {
                    needle.push(alphabet[code % 3]);
                    code /= 3;
                }
                for &hay in hays {
                    let expected_first = (0..=hay.len().saturating_sub(len))
                        .find(|&i| hay.len() >= len && &hay[i..i + len] == needle.as_slice());
                    let expected_last = (0..=hay.len().saturating_sub(len))
                        .rfind(|&i| hay.len() >= len && &hay[i..i + len] == needle.as_slice());
                    let mut b1 = 10_000usize;
                    let mut b2 = 10_000usize;
                    assert_eq!(
                        find_bytes_budgeted(hay, &needle, &mut b1),
                        Ok(expected_first),
                        "find_bytes_budgeted mismatch needle={:?} hay={:?}",
                        needle,
                        hay
                    );
                    assert_eq!(
                        rfind_bytes_budgeted(hay, &needle, &mut b2),
                        Ok(expected_last),
                        "rfind_bytes_budgeted mismatch needle={:?} hay={:?}",
                        needle,
                        hay
                    );
                }
            }
        }

        // Budget enforcement for byte searches.
        let huge = alloc::vec![b'a'; 200_000];
        let mut tiny = 1usize;
        assert_eq!(
            find_bytes_budgeted(&huge, b"ab", &mut tiny),
            Err(GraphemeBudgetExceeded)
        );
        let mut tiny2 = 1usize;
        assert_eq!(
            rfind_bytes_budgeted(&huge, b"ba", &mut tiny2),
            Err(GraphemeBudgetExceeded)
        );
        let mut tiny3 = 1usize;
        assert_eq!(
            find_bytes_budgeted(&huge, b"z", &mut tiny3),
            Err(GraphemeBudgetExceeded)
        );
        let mut tiny4 = 1usize;
        assert_eq!(
            rfind_bytes_budgeted(&huge, b"z", &mut tiny4),
            Err(GraphemeBudgetExceeded)
        );

        // Exhaustive oracle for `grapheme_index_of_from` and `grapheme_last_index_of_from`.
        let naive_first_from = |hay: &str, needle: &str, from: usize| -> Option<usize> {
            let clusters: Vec<(usize, &str)> = GraphemeIndices::new(hay).collect();
            if from > clusters.len() {
                return None;
            }
            if needle.is_empty() {
                return Some(from);
            }
            let ends: Vec<usize> = clusters.iter().map(|(s, g)| s + g.len()).collect();
            for (gi, &(start, _)) in clusters.iter().enumerate().skip(from) {
                if hay[start..].starts_with(needle) {
                    let end = start + needle.len();
                    if end == hay.len() || ends.binary_search(&end).is_ok() {
                        return Some(gi);
                    }
                }
            }
            None
        };
        let naive_last_from = |hay: &str, needle: &str, max_gi: usize| -> Option<usize> {
            let clusters: Vec<(usize, &str)> = GraphemeIndices::new(hay).collect();
            if max_gi > clusters.len() {
                return None;
            }
            if needle.is_empty() {
                return Some(max_gi);
            }
            let ends: Vec<usize> = clusters.iter().map(|(s, g)| s + g.len()).collect();
            let mut found = None;
            for (gi, &(start, _)) in clusters.iter().enumerate() {
                if gi > max_gi {
                    break;
                }
                if hay[start..].starts_with(needle) {
                    let end = start + needle.len();
                    if end == hay.len() || ends.binary_search(&end).is_ok() {
                        found = Some(gi);
                    }
                }
            }
            found
        };

        let unicode_hays = [
            "",
            "abcabc",
            "aaaa",
            "e\u{0301}e\u{0301}",
            "ee\u{0301}",
            "e\u{0301}e",
            "a\u{0301}a\u{0301}a",
            "\r\n\r\n\r",
            "\u{1F1FA}\u{1F1F8}\u{1F1FA}\u{1F1F8}\u{1F1FA}",
            "👨\u{200D}👩\u{200D}👧x👨\u{200D}👩",
            "가\u{11A8}가a\u{0301}\u{0302}a\u{0301}",
        ];
        let unicode_needles = [
            "",
            "a",
            "aa",
            "abc",
            "e",
            "e\u{0301}",
            "a\u{0301}",
            "a\u{0301}a",
            "\u{0301}",
            "\r",
            "\n",
            "\r\n",
            "\r\n\r",
            "\u{1F1FA}",
            "\u{1F1FA}\u{1F1F8}",
            "\u{1F1F8}\u{1F1FA}",
            "👨",
            "👨\u{200D}👩",
            "가",
            "가\u{11A8}",
            "x",
            "missing",
        ];
        for hay in unicode_hays {
            let glen = grapheme_len(hay);
            for needle in unicode_needles {
                for off in 0..=(glen + 2) {
                    assert_eq!(
                        grapheme_index_of_from(hay, needle, off),
                        naive_first_from(hay, needle, off),
                        "grapheme_index_of_from mismatch hay={:?} needle={:?} off={}",
                        hay,
                        needle,
                        off
                    );
                    assert_eq!(
                        grapheme_last_index_of_from(hay, needle, off),
                        naive_last_from(hay, needle, off),
                        "grapheme_last_index_of_from mismatch hay={:?} needle={:?} off={}",
                        hay,
                        needle,
                        off
                    );
                }
            }
        }

        // Budget enforcement for `_from_budgeted`.
        let huge_ascii = "a".repeat(200_000);
        let mut bg1 = 1usize;
        assert_eq!(
            grapheme_index_of_from_budgeted(&huge_ascii, "b", 10, &mut bg1),
            Err(GraphemeBudgetExceeded)
        );
        let mut bg2 = 1usize;
        assert_eq!(
            grapheme_last_index_of_from_budgeted(&huge_ascii, "b", 100_000, &mut bg2),
            Err(GraphemeBudgetExceeded)
        );
    }
}
