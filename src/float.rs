//! Exact conversions of rationals to IEEE-754 doubles and decimal strings.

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

#[must_use]
pub fn round_half_even(r: &BigRational) -> BigInt {
    div_round_half_even(r.numer(), r.denom())
}

/// Build an f64 from an integer mantissa `q` (|q| <= 2^53) and exponent with
/// `q * 2^e` exactly representable (or overflowing).
fn compose(neg: bool, q: &BigInt, e: i64) -> f64 {
    if q.is_zero() {
        return if neg { -0.0 } else { 0.0 };
    }
    let mut mant: u64 = q.try_into().expect("mantissa fits");
    let mut ex = e;
    // normalize to [2^52, 2^53) when possible
    while mant >= (1u64 << 53) {
        mant >>= 1; // only happens for exact even carries
        ex += 1;
    }
    while mant < (1u64 << 52) && ex > -1074 {
        mant <<= 1;
        ex -= 1;
    }
    let bits: u64 = if mant < (1u64 << 52) {
        // subnormal, ex == -1074
        mant
    } else {
        let biased = ex + 52 + 1023;
        if biased >= 2047 {
            return if neg { f64::NEG_INFINITY } else { f64::INFINITY };
        }
        ((biased as u64) << 52) | (mant - (1u64 << 52))
    };
    let v = f64::from_bits(bits);
    if neg { -v } else { v }
}

/// Correctly rounded (nearest, ties to even) value of `n / d`.
#[must_use]
pub fn rational_to_f64(r: &BigRational) -> f64 {
    let neg = r.is_negative();
    let n = r.numer().abs();
    let d = r.denom().clone();
    if n.is_zero() {
        return 0.0;
    }
    // exponent estimate: 2^E <= n/d < 2^(E+1)
    let mut big_e = n.bits() as i64 - d.bits() as i64;
    let ge = |e: i64| -> bool {
        // n/d >= 2^e ?
        if e >= 0 { n >= (&d << (e as usize)) } else { (&n << ((-e) as usize)) >= d }
    };
    if !ge(big_e) {
        big_e -= 1;
    }
    if big_e > 1100 {
        return if neg { f64::NEG_INFINITY } else { f64::INFINITY };
    }
    let qe = (big_e - 52).max(-1074);
    // q = round(n/d * 2^-qe)
    let q = if qe >= 0 {
        div_round_half_even(&n, &(&d << (qe as usize)))
    } else {
        div_round_half_even(&(&n << ((-qe) as usize)), &d)
    };
    if q.bits() > 54 {
        return if neg { f64::NEG_INFINITY } else { f64::INFINITY };
    }
    compose(neg, &q, qe)
}

/// Correctly rounded value of `m * 2^e`.
#[must_use]
pub fn dyadic_to_f64(m: &BigInt, e: i64) -> f64 {
    if e >= 0 {
        rational_to_f64(&BigRational::from_integer(m << (e as usize)))
    } else {
        rational_to_f64(&BigRational::new(m.clone(), BigInt::one() << ((-e) as usize)))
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
        for &v in &[1.0f64, 0.1, 1e300, 5e-324, 2.2250738585072014e-308, 123456.789, -7.25, 1.7976931348623157e308] {
            let (m, e) = decompose(v);
            assert_eq!(dyadic_to_f64(&m, e), v);
        }
        assert_eq!(rational_to_f64(&BigRational::new(1.into(), 3.into())), 1.0 / 3.0);
        assert_eq!(rational_to_f64(&BigRational::new(1.into(), 10.into())), 0.1);
        assert_eq!(format_scaled(&BigInt::from(-5), 3), "-0.005");
    }

    fn decompose(v: f64) -> (BigInt, i64) {
        let bits = v.to_bits();
        let neg = bits >> 63 == 1;
        let ex = ((bits >> 52) & 0x7ff) as i64;
        let frac = bits & ((1 << 52) - 1);
        let (m, e) = if ex == 0 { (frac, -1074) } else { (frac | (1 << 52), ex - 1075) };
        let m = BigInt::from(m);
        (if neg { -m } else { m }, e)
    }
}
