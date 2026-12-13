//! Exact conversions of rationals to IEEE-754 binary floats (`f64`, `f32`)
//! and decimal strings.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Round `n / d` (d > 0) to the nearest integer, ties to even.
#[must_use]
pub fn div_round_half_even(n: &BigInt, d: &BigInt) -> BigInt {
    let (q, r) = n.div_mod_floor(d);
    let twice: BigInt = &r * BigInt::from(2);
    match twice.cmp(d) {
        std::cmp::Ordering::Less => q,
        std::cmp::Ordering::Greater => q + 1,
        std::cmp::Ordering::Equal => {
            if q.is_even() {
                q
            } else {
                q + 1
            }
        }
    }
}

/// Round `r` to the nearest integer, ties to even.
#[must_use]
pub fn round_half_even(r: &BigRational) -> BigInt {
    div_round_half_even(r.numer(), r.denom())
}

/// `bits(n) - bits(d)`: the binary exponent of `n / d` up to one.
pub(crate) fn bits_diff(n: &BigInt, d: &BigInt) -> i64 {
    // Bit lengths of in-memory integers are far below 2^63.
    let bits = |x: &BigInt| i64::try_from(x.bits()).expect("bit length fits in i64");
    bits(n) - bits(d)
}

/// An IEEE-754 binary interchange format.
///
/// Only formats with `frac_bits <= 61` and `frac_bits + 2 <= width <= 64`
/// (at least one exponent bit besides the sign) are supported by
/// [`round_pack`] and [`rational_to_bits`]; `bias` must be the IEEE bias for
/// that exponent width.  `BINARY64` and `BINARY32` are the formats this crate
/// uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Format {
    /// Stored fraction bits (52 for binary64, 23 for binary32).
    pub frac_bits: u32,
    /// Exponent bias (1023, 127).
    pub bias: i64,
    /// Total width in bits (64, 32).
    pub width: u32,
}

impl Format {
    /// IEEE-754 binary64 (`f64`).
    pub const BINARY64: Self = Self { frac_bits: 52, bias: 1023, width: 64 };
    /// IEEE-754 binary32 (`f32`).
    pub const BINARY32: Self = Self { frac_bits: 23, bias: 127, width: 32 };

    /// Exponent of the smallest quantum (`2^-1074`, `2^-149`).
    #[must_use]
    pub const fn min_quantum(self) -> i64 {
        1 - self.bias - self.frac_bits as i64
    }
    /// Values at or above `2^max_top()` overflow to infinity (so do values
    /// within half an ulp below it, by rounding).
    #[must_use]
    pub const fn max_top(self) -> i64 {
        self.bias + 1
    }
    /// Bit pattern of +infinity.
    #[must_use]
    pub const fn infinity(self) -> u64 {
        ((1u64 << (self.width - 1 - self.frac_bits)) - 1) << self.frac_bits
    }
    /// The sign bit.
    #[must_use]
    pub const fn sign_bit(self) -> u64 {
        1u64 << (self.width - 1)
    }
    /// Whether this format is in the range documented on [`Format`].
    const fn is_supported(self) -> bool {
        self.frac_bits <= 61 && self.frac_bits + 2 <= self.width && self.width <= 64
    }
}

/// The correctly rounded (nearest, ties to even) bit pattern, in format
/// `fmt`, of `±(m + δ)·2^e` where `δ = 0` if `!sticky` and `0 < δ < 1`
/// otherwise.
///
/// This is the only place where IEEE rounding happens; it works on machine
/// integers so that it can be (and is) verified exhaustively with the Kani
/// model checker against the hardware's own rounding (see `proofs` below and
/// `verification/README.md`).
///
/// Precondition when `sticky`: `m != 0` and at least one bit of `m` is
/// discarded, i.e. the result's quantum exceeds `2^e`.  Callers pass two
/// guard bits.  `fmt` must be a supported [`Format`].  Any `e` is accepted;
/// exponent arithmetic saturates.
#[must_use]
pub const fn round_pack(neg: bool, m: u64, e: i64, sticky: bool, fmt: Format) -> u64 {
    debug_assert!(fmt.is_supported(), "unsupported Format");
    debug_assert!(!sticky || m != 0, "round_pack: sticky requires m != 0");
    let sign = if neg { fmt.sign_bit() } else { 0 };
    if m == 0 {
        return sign;
    }
    let frac = fmt.frac_bits as i64;
    let lead = 63 - m.leading_zeros() as i64;
    let top = e.saturating_add(lead); // value in [2^top, 2^(top+1))
    if top >= fmt.max_top() {
        return sign | fmt.infinity();
    }
    let min_q = fmt.min_quantum();
    let q = if top.saturating_sub(frac) > min_q { top - frac } else { min_q }; // quantum exponent
    let shift = q.saturating_sub(e); // number of low bits of m to discard
    debug_assert!(!sticky || shift > 0, "round_pack: sticky requires a discarded bit");
    // reason (casts below): -63 <= shift <= 0 in the first branch, because
    // q >= top - frac = e + lead - frac with lead <= 63; 1 <= shift <= 63 in
    // the last branch.  Proved in range by the Kani harnesses.
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
    let (mut mant, half, more) = if shift <= 0 {
        // exact: no bits discarded
        (m << (-shift) as u32, false, sticky)
    } else if shift > 64 {
        (0, false, true)
    } else if shift == 64 {
        (0, m >> 63 == 1, (m << 1) != 0 || sticky)
    } else {
        let s = shift as u32;
        let dropped = m & ((1u64 << s) - 1);
        let h = 1u64 << (s - 1);
        (m >> s, dropped & h != 0, (dropped & (h - 1)) != 0 || sticky)
    };
    if half && (more || mant & 1 == 1) {
        mant += 1;
    }
    // mant <= 2^(frac+1).  Subnormal (q == min_q, mant < 2^(frac+1)): the bits
    // are mant itself (mant == 2^frac is the smallest normal).
    let one = 1u64 << fmt.frac_bits;
    if q == min_q && mant < (one << 1) {
        return sign | mant;
    }
    let (mant, q) = if mant == one << 1 { (mant >> 1, q + 1) } else { (mant, q) };
    let biased = q + frac + fmt.bias;
    if biased >= (1 << (fmt.width - 1 - fmt.frac_bits)) - 1 {
        return sign | fmt.infinity();
    }
    // reason: 1 <= biased < 2^(exponent bits) - 1 here (normal number)
    #[allow(clippy::cast_sign_loss)]
    let biased = biased as u64;
    sign | (biased << fmt.frac_bits) | (mant - one)
}

/// Correctly rounded bit pattern of the rational `r` in format `fmt`.
///
/// # Panics
///
/// Never for a supported [`Format`] (such as `BINARY64`, `BINARY32`): the
/// scaled quotient has at most `frac_bits + 3 <= 64` bits.  Unsupported
/// formats may panic.
#[must_use]
pub fn rational_to_bits(r: &BigRational, fmt: Format) -> u64 {
    debug_assert!(fmt.is_supported(), "unsupported Format");
    let neg = r.is_negative();
    let n = r.numer().abs();
    let d = r.denom();
    if n.is_zero() {
        return 0;
    }
    // exponent: 2^E <= n/d < 2^(E+1)
    let mut big_e = bits_diff(&n, d);
    let ge = |e: i64| -> bool { if e >= 0 { n >= (d << e.unsigned_abs()) } else { (&n << e.unsigned_abs()) >= *d } };
    if !ge(big_e) {
        big_e -= 1;
    }
    if big_e >= fmt.max_top() {
        return round_pack(neg, 1, fmt.max_top(), false, fmt); // infinity
    }
    let frac = i64::from(fmt.frac_bits);
    // two guard bits below the result's quantum, plus a sticky bit
    let qe = (big_e - frac).max(fmt.min_quantum()) - 2;
    let (num, den) = if qe >= 0 { (n, d << qe.unsigned_abs()) } else { (n << qe.unsigned_abs(), d.clone()) };
    let (m, rem) = num.div_rem(&den);
    // m < 2^(frac + 3) by the choice of qe
    let m = u64::try_from(m).expect("mantissa with guard bits fits in u64");
    if m == 0 {
        // |r| < 2^(min_quantum - 2): rounds to zero
        return round_pack(neg, 0, 0, false, fmt);
    }
    round_pack(neg, m, qe, !rem.is_zero(), fmt)
}

/// Correctly rounded (nearest, ties to even) `f64` value of `r`.
#[must_use]
pub fn rational_to_f64(r: &BigRational) -> f64 {
    f64::from_bits(rational_to_bits(r, Format::BINARY64))
}

/// Correctly rounded (nearest, ties to even) `f32` value of `r`.
///
/// # Panics
///
/// Never in practice: the binary32 bit pattern always fits in `u32`.
#[must_use]
pub fn rational_to_f32(r: &BigRational) -> f32 {
    f32::from_bits(u32::try_from(rational_to_bits(r, Format::BINARY32)).expect("binary32 bits fit in u32"))
}

/// Correctly rounded value of `m * 2^e`.
#[must_use]
pub fn dyadic_to_f64(m: &BigInt, e: i64) -> f64 {
    if !m.is_zero() {
        // |m·2^e| ∈ [2^(top-1), 2^top): settle overflow and underflow without
        // materializing a huge shift
        let fmt = Format::BINARY64;
        let top = i64::try_from(m.bits()).unwrap_or(i64::MAX).saturating_add(e);
        if top > fmt.max_top() {
            return f64::from_bits(round_pack(m.is_negative(), 1, fmt.max_top(), false, fmt));
        }
        if top < fmt.min_quantum() {
            // below half the smallest subnormal
            return f64::from_bits(round_pack(m.is_negative(), 0, 0, false, fmt));
        }
    }
    if e >= 0 {
        rational_to_f64(&BigRational::from_integer(m << e.unsigned_abs()))
    } else {
        rational_to_f64(&BigRational::new(m.clone(), BigInt::one() << e.unsigned_abs()))
    }
}

/// Format the integer `n` as a decimal with `digits` digits after the point.
#[must_use]
pub fn format_scaled(n: &BigInt, digits: usize) -> String {
    let neg = n.is_negative();
    let s = n.abs().to_string();
    let s = if s.len() <= digits { format!("{}{}", "0".repeat(digits + 1 - s.len()), s) } else { s };
    let (ip, fp) = s.split_at(s.len() - digits);
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    out.push_str(ip);
    if digits > 0 {
        out.push('.');
        out.push_str(fp);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn conversions() {
        for &v in
            &[1.0f64, 0.1, 1e300, 5e-324, 2.225_073_858_507_201_4e-308, 123_456.789, -7.25, 1.797_693_134_862_315_7e308]
        {
            let (m, e) = decompose(v);
            assert_eq!(f64::to_bits(dyadic_to_f64(&m, e)), f64::to_bits(v));
        }
        assert_eq!(f64::to_bits(rational_to_f64(&BigRational::new(1.into(), 3.into()))), f64::to_bits(1.0 / 3.0));
        assert_eq!(f64::to_bits(rational_to_f64(&BigRational::new(1.into(), 10.into()))), f64::to_bits(0.1));
        assert_eq!(format_scaled(&BigInt::from(-5), 3), "-0.005");
    }

    fn decompose(v: f64) -> (BigInt, i64) {
        let bits = v.to_bits();
        let neg = bits >> 63 == 1;
        let ex = ((bits >> 52) & 0x7ff).cast_signed(); // 11-bit field: exact
        let frac = bits & ((1 << 52) - 1);
        let (m, e) = if ex == 0 { (frac, -1074) } else { (frac | (1 << 52), ex - 1075) };
        let m = BigInt::from(m);
        (if neg { -m } else { m }, e)
    }
}

/// Kani proofs: `round_pack` agrees bit-for-bit with IEEE-754 rounding as
/// performed by the hardware / compiler builtins, for every input with `e`
/// in the harness range (binary64: `[-1200, 1100]`, binary32: `[-300, 200]`)
/// that meets the sticky precondition.
///
/// Run with `cargo kani` (see `verification/README.md`).
#[cfg(kani)]
mod proofs {
    use super::{Format, round_pack};

    /// `x = 2m + sticky` at exponent `e - 1` rounds exactly like `(m + δ)·2^e`
    /// whenever at least one bit of `m` is discarded (the precondition).
    fn odd_extension(m: u64, e: i64, sticky: bool) -> (u128, i64) {
        ((u128::from(m) << 1) | u128::from(sticky), e - 1)
    }

    /// Integer half-even rounding of `x · 2^(ex - min_q)` (subnormal range).
    fn subnormal_units(x: u128, ex: i64, min_q: i64) -> u128 {
        let s = min_q - ex;
        if s <= 0 {
            x << (-s)
        } else if s >= 128 {
            0
        } else {
            let kept = x >> s;
            let dropped = x & ((1u128 << s) - 1);
            let half = 1u128 << (s - 1);
            if dropped > half || (dropped == half && kept & 1 == 1) { kept + 1 } else { kept }
        }
    }

    fn precondition(m: u64, e: i64, sticky: bool, fmt: Format) {
        if sticky {
            let lead = 63 - i64::from(m.leading_zeros());
            let q = (lead + e - i64::from(fmt.frac_bits)).max(fmt.min_quantum());
            kani::assume(m != 0 && q - e >= 1);
        }
    }

    fn oracle64(neg: bool, m: u64, e: i64, sticky: bool) -> u64 {
        let (x, ex) = odd_extension(m, e, sticky);
        let lead = 127 - i64::from(x.leading_zeros());
        let v = if lead + ex < -1022 {
            f64::from_bits(subnormal_units(x, ex, -1074) as u64)
        } else {
            // correctly rounded conversion, then exact power-of-two scaling
            let mut f = x as f64;
            let mut k = ex;
            while k != 0 {
                let s = k.clamp(-1000, 1000);
                f *= f64::from_bits(((1023 + s) as u64) << 52);
                k -= s;
            }
            f
        };
        (if neg { -v } else { v }).to_bits()
    }

    fn oracle32(neg: bool, m: u64, e: i64, sticky: bool) -> u64 {
        let (x, ex) = odd_extension(m, e, sticky);
        let lead = 127 - i64::from(x.leading_zeros());
        let v = if lead + ex < -126 {
            f32::from_bits(subnormal_units(x, ex, -149) as u32)
        } else {
            let mut f = x as f32;
            let mut k = ex;
            while k != 0 {
                let s = k.clamp(-120, 120);
                f *= f32::from_bits(((127 + s) as u32) << 23);
                k -= s;
            }
            f
        };
        u64::from((if neg { -v } else { v }).to_bits())
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn round_pack_binary64_is_ieee_nearest_even() {
        let (neg, m, e, sticky): (bool, u64, i64, bool) = (kani::any(), kani::any(), kani::any(), kani::any());
        kani::assume((-1200..=1100).contains(&e));
        precondition(m, e, sticky, Format::BINARY64);
        assert_eq!(round_pack(neg, m, e, sticky, Format::BINARY64), oracle64(neg, m, e, sticky));
    }

    #[kani::proof]
    #[kani::unwind(8)]
    fn round_pack_binary32_is_ieee_nearest_even() {
        let (neg, m, e, sticky): (bool, u64, i64, bool) = (kani::any(), kani::any(), kani::any(), kani::any());
        kani::assume((-300..=200).contains(&e));
        precondition(m, e, sticky, Format::BINARY32);
        assert_eq!(round_pack(neg, m, e, sticky, Format::BINARY32), oracle32(neg, m, e, sticky));
    }
}
