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
        q = q + Real::pi() * r(k % 5);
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
