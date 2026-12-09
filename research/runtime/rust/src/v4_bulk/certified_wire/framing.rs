//! Bounded byte framing. The same source is extracted for the Lean audit.

/// The exclusive end of the body of a single LF or CRLF-terminated receipt.
/// Internal separators are handled by the field reader, not by this helper.
pub fn receipt_body_end(s: &[u8]) -> Option<usize> {
    if s.is_empty() || s.len() > 1048576 {
        return None;
    }
    let last = s.len() - 1;
    if s[last] != 10 {
        return None;
    }
    if last > 0 && s[last - 1] == 13 {
        Some(last - 1)
    } else {
        Some(last)
    }
}

/// End of the field starting at `start`, or the length when no space remains.
/// As with split(' '), empty fields are retained by the caller.
pub fn field_end(s: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < s.len() {
        if s[i] == 32 {
            break;
        }
        i += 1;
    }
    i
}
