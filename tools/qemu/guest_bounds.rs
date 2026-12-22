// Use guest-width arithmetic even in the host tests.
pub fn arguments(handle: u64, ptr: u64) -> Option<(u32, u32)> {
    Some((handle.try_into().ok()?, ptr.try_into().ok()?))
}

pub fn key_in_bounds(ptr: u32, packet: u32, len: u32, top: u32) -> bool {
    let (Some(stop), Some(end), Some(bottom)) = (
        ptr.checked_add(4),
        packet.checked_add(len),
        top.checked_sub(1024),
    ) else {
        return false;
    };
    ptr != 0 && ((packet <= ptr && stop <= end) || (bottom <= ptr && stop <= top))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_truncated_args_and_wrapped_key_ranges() {
        assert_eq!(arguments(1, 0x1004), Some((1, 0x1004)));
        assert_eq!(arguments(1, (1 << 32) + 0x1004), None);
        assert_eq!(arguments((1 << 32) + 1, 0x1004), None);
        let valid = |p| key_in_bounds(p, 0x1000, 8, 0x4000);
        for p in [0x1000, 0x1004, 0x3c00, 0x3ffc] {
            assert!(valid(p));
        }
        for p in [0, 0xfff, 0x1005, 0x3bff, 0x3ffd, u32::MAX - 2] {
            assert!(!valid(p));
        }
        assert!(!key_in_bounds(0x3c00, u32::MAX, 2, 0x4000));
        assert!(!key_in_bounds(0x1000, 0x1000, 8, 1));
    }
}
