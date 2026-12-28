macro_rules! shared {
    ($t:ty, $whole:ident, $strict:ident) => {
        pub fn $whole(a: $t, b: $t, k: u32) -> (Vec<$t>, Vec<Option<$t>>, Vec<u32>, Vec<bool>) {
            let over = [
                a.overflowing_add(b),
                a.overflowing_sub(b),
                a.overflowing_mul(b),
            ];
            let mut same = vec![
                a.rotate_left(k),
                a.rotate_right(k),
                a.swap_bytes(),
                a.reverse_bits(),
                a.saturating_mul(b),
                a.saturating_pow(k),
                a.wrapping_pow(k),
                a.wrapping_shl(k),
                a.wrapping_shr(k),
                a.wrapping_neg(),
            ];
            same.extend(over.iter().map(|pair| pair.0));
            let held = vec![
                a.checked_pow(k),
                a.checked_shl(k),
                a.checked_shr(k),
                a.checked_div(b),
                a.checked_rem(b),
                a.checked_div_euclid(b),
                a.checked_rem_euclid(b),
                a.checked_neg(),
            ];
            let counts = vec![
                a.count_ones(),
                a.count_zeros(),
                a.leading_zeros(),
                a.trailing_zeros(),
                a.leading_ones(),
                a.trailing_ones(),
                <$t>::BITS,
                a.checked_ilog2().unwrap_or(999),
                a.checked_ilog10().unwrap_or(999),
                a.checked_ilog(b).unwrap_or(999),
            ];
            (same, held, counts, over.iter().map(|pair| pair.1).collect())
        }

        pub fn $strict(kind: u8, a: $t, b: $t) -> $t {
            match kind % 9 {
                0 => a.wrapping_div(b),
                1 => a.wrapping_rem(b),
                2 => a.div_euclid(b),
                3 => a.rem_euclid(b),
                4 => a.isqrt(),
                5 => a.ilog2() as $t,
                6 => a.ilog10() as $t,
                7 => a.clamp(b, 9),
                _ => a.ilog(b) as $t,
            }
        }
    };
}

shared!(u8, count_u8, strict_u8);
shared!(i8, count_i8, strict_i8);
shared!(i64, count_i64, strict_i64);
shared!(u64, count_u64, strict_u64);

pub fn only_signed(a: i8, b: i8, n: u8) -> (Vec<i8>, Vec<Option<i8>>, Vec<u8>, Vec<bool>) {
    (
        vec![
            a.signum(),
            a.wrapping_abs(),
            a.saturating_abs(),
            a.saturating_neg(),
            a.midpoint(b),
            n.cast_signed(),
        ],
        vec![
            a.checked_abs(),
            a.checked_add_unsigned(n),
            a.checked_sub_unsigned(n),
        ],
        vec![
            a.unsigned_abs(),
            a.abs_diff(b),
            a.cast_unsigned(),
            n.saturating_add_signed(a),
            n.wrapping_add_signed(a),
            n.checked_add_signed(a).unwrap_or(77),
        ],
        vec![a.is_negative(), a.is_positive()],
    )
}

pub fn only_unsigned(kind: u8, a: u8, b: u8) -> (u8, Option<u8>, bool, bool, u8) {
    let one = match kind % 4 {
        0 => a.div_ceil(b),
        1 => a.next_multiple_of(b),
        2 => a.next_power_of_two(),
        _ => (a as i8).abs() as u8,
    };
    (
        one,
        a.checked_next_power_of_two(),
        a.is_power_of_two(),
        a.is_multiple_of(b),
        a.midpoint(b),
    )
}
