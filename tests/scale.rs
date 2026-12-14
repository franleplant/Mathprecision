//! Workloads that used to hang or overflow the stack; each must finish quickly.

use mathprecision::Real;

fn r(n: i64) -> Real {
    Real::from(n)
}

#[test]
fn sums_of_radicals_are_evaluated_lazily() {
    let s: Real = (1..=30).map(|k| r(k).sqrt().unwrap()).sum();
    assert_eq!(s.to_f64().to_bits(), 112.082_845_215_692_91_f64.to_bits());
    assert!(s > r(112) && s < r(113));
    let c = r(2).cbrt() + r(3).cbrt() + r(5).cbrt() + r(7).cbrt();
    assert_eq!(c.to_decimal(30), "6.325077749651367637641074630151");
}

#[test]
fn long_chains_do_not_overflow_the_stack() {
    let mut q = Real::zero();
    for k in 0..20_000 {
        q += Real::pi() * r(k % 5);
    }
    assert_eq!(q, Real::pi() * r(40_000));
}

#[test]
fn trig_sums_and_sorting() {
    let s: Real = (1..=100).map(|k| r(k).sin()).sum();
    assert_eq!(s.to_scientific(12), "-1.27171013660e-1");
    let mut v: Vec<Real> = (1..=200).map(|k| (r(k).sqrt().unwrap() * Real::pi()).sin() + r(k).ln().unwrap()).collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    assert!(v.windows(2).all(|w| w[0].to_f64() <= w[1].to_f64()));
}

#[test]
fn resource_limits_return_errors_instead_of_hanging() {
    use mathprecision::Error;
    assert!("1e99999999".parse::<Real>().is_err());
    assert!("1e-99999999".parse::<Real>().is_err());
    assert_eq!("1e-1000".parse::<Real>().unwrap().to_f64().to_bits(), 0.0f64.to_bits());
    assert!(matches!(r(2).powi(1_000_000_000_000), Err(Error::Domain(_))));
    assert_eq!(r(-1).powi(1_000_000_000_001).unwrap(), r(-1));
    assert!(matches!(Real::pi().try_to_scientific(0), Err(Error::Domain(_))));
}

#[test]
fn huge_negative_exponentials_are_tiny() {
    let tiny = (-r(10).powi(16).unwrap()).exp();
    assert_eq!(tiny.to_f64().to_bits(), 0.0f64.to_bits());
    assert!(tiny > Real::zero());
    assert_eq!((r(1) + (-r(100_000)).exp()).to_f64().to_bits(), 1.0f64.to_bits());
}

#[test]
fn negative_values_rounding_to_zero_keep_their_sign() {
    assert_eq!(format!("{:.2}", Real::rational(-1, 1000)), "-0.00");
    assert_eq!(format!("{:.0}", Real::rational(-1, 2)), "-0");
    assert_eq!(format!("{:.2}", Real::rational(1, 1000)), "0.00");
}

#[test]
fn exp_of_log_with_huge_denominator_does_not_panic_or_hang() {
    let x = r(2).ln().unwrap() * Real::rational(1, 1_i64 << 40);
    // Must answer (any answer) rather than panic.
    let _ = (x.exp() * x.exp()).try_eq(&(x * r(2)).exp());
    let y = r(2).ln().unwrap() * Real::rational(1, 1_000_003);
    let _ = y.exp().to_rational();
    // Small denominators are still certified exactly.
    assert_eq!((r(3).ln().unwrap() * Real::rational(1, 2)).exp(), r(3).sqrt().unwrap());
}

#[test]
fn equal_values_built_on_different_threads_compare_equal() {
    let vals: Vec<Real> = std::thread::scope(|s| {
        #[allow(clippy::needless_collect, reason = "spawn all threads before joining any")]
        let hs: Vec<_> = (0..8)
            .map(|_| {
                s.spawn(|| {
                    let v = (r(7) + Real::pi()).atan();
                    assert!(!v.is_rational()); // forces the symbolic form concurrently
                    v
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for v in &vals[1..] {
        assert_eq!(v.try_eq(&vals[0]), Ok(true));
    }
}

#[test]
fn limits_apply_to_values_not_representations() {
    // a base that is exactly 1, reached through a root
    let one = r(4).sqrt().unwrap() / r(2);
    assert_eq!(one.powi(1 << 25).unwrap(), r(1));
    // long exact mantissas within the exponent limit parse
    let long = format!("0.{}1", "0".repeat(9_999));
    assert!(long.parse::<Real>().unwrap() > Real::zero());
}

#[test]
fn lower_exp_marks_undecidable_values_as_approximate() {
    // ln(1+π) + ln(1-π+π²) - ln(1+π³) is zero but not recognized as such:
    // logs of non-monomials are separate uncertified generators
    let p = Real::pi();
    let l = |x: Real| x.ln().unwrap();
    let x = l(r(1) + &p) + l(r(1) - &p + &p * &p) - l(r(1) + p.powi(3).unwrap()) + r(10);
    assert_eq!(format!("{x:.3e}"), "~1.000e1");
}

#[test]
fn values_containing_huge_exponentials_are_handled_symbolically() {
    let a = r(10).powi(16).unwrap().exp();
    assert!(a.is_huge());
    assert_eq!(a, a.clone());
    assert_eq!((&a - &a).signum(), 0);
    assert!(a.try_signum().is_ok_and(|s| s == 1));
    let one = &a * &(-r(10).powi(16).unwrap()).exp();
    assert_eq!(one.to_f64().to_bits(), 1.0_f64.to_bits());
    assert_eq!(one.floor(), 1.into());
    assert_eq!(format!("{one}"), "1.00000000000000000000");
    assert_eq!(format!("{a}"), "<exp overflow>");
    assert_eq!(format!("{a:e}"), "<exp overflow>");
    assert!(format!("{a:?}").contains("<exp overflow>"));
    assert!(a.try_to_f64().is_err());
    assert!(!(&a + &r(1)).try_eq(&a).unwrap());
}
