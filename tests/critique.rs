//! Cases the design critique listed as outside the decided class, now decided.

use mathprecision::Real;

fn r(n: i64) -> Real {
    Real::from(n)
}
fn s(n: i64) -> Real {
    r(n).sqrt().unwrap()
}
fn q(a: i64, b: i64) -> Real {
    Real::rational(a, b)
}
fn phi() -> Real {
    (r(1) + s(5)) / r(2)
}

#[test]
fn exponentials_of_algebraic_numbers_split_over_radicals() {
    // keys are radicals Π p^e (Besicovitch basis), found by LLL and verified exactly
    assert_eq!(s(2).exp() * s(3).exp(), (s(2) + s(3)).exp());
    assert_eq!(r(2).cbrt().exp().powi(3).unwrap(), (r(2).cbrt() * r(3)).exp());
    let x = s(2) + s(3);
    assert_eq!(x.sin().powi(2).unwrap() + x.cos().powi(2).unwrap(), r(1));
    assert!((s(2) + s(3)).exp().is_certified());
    assert!(s(2).exp() < s(3).exp());
}

#[test]
fn logarithms_of_algebraic_numbers_are_certified_and_related() {
    let l = |x: Real| x.ln().unwrap();
    assert!(l(r(1) + s(2)).is_certified());
    assert!(l(phi()).is_certified());
    // relations among algebraic logs, found by LLL and verified exactly
    assert_eq!(l(phi()) * r(2), l(phi() + r(1)));
    assert_eq!(l(phi()) * r(3), l(r(2) + s(5)));
    assert!((l(r(2) + s(3)) + l(r(2) - s(3))).is_zero());
    assert_eq!(l(r(2) + s(2)), l(r(2)) / r(2) + l(r(1) + s(2)));
    assert_eq!(l(s(2) + s(3)) * r(2), l(r(5) + r(2) * s(6)));
    assert_eq!(r(1).asinh(), l(r(1) + s(2)));
    // independent logs are decided apart
    assert_ne!(l(phi()), l(r(1) + s(2)) / r(2));
    // a non-radical cubic unit (the plastic number)
    let rho = Real::roots_of(&[-1, -1, 0, 1]).remove(0);
    assert!(l(rho.clone()).is_certified());
    assert_eq!(l(rho.clone() * rho.clone()), l(rho) * r(2));
}

#[test]
fn inverse_trigonometric_functions_undo_the_forward_ones() {
    assert_eq!(r(1).sin().asin().unwrap(), r(1));
    assert_eq!(r(2).cos().acos().unwrap(), r(2));
    assert_eq!(r(1).tan().unwrap().atan(), r(1));
    assert_eq!(r(3).sin().asin().unwrap(), Real::pi() - r(3));
    assert_eq!(q(1, 3).asin().unwrap().sin(), q(1, 3));
    assert!(r(1).sin().asin().unwrap().is_certified());
}

#[test]
fn arctangents_of_algebraic_numbers_are_related() {
    assert_eq!((s(5) - r(2)).atan(), q(1, 2).atan() / r(2));
    assert_eq!(s(3).atan(), Real::pi() / r(3));
    assert_eq!(s(2).atan() + (s(2) / r(2)).atan(), Real::pi() / r(2));
}

#[test]
fn large_and_fine_multiples_of_angles() {
    let one = r(1);
    let sc = |x: &Real| x.sin().powi(2).unwrap() + x.cos().powi(2).unwrap();
    assert_eq!(sc(&r(1000)), one);
    assert_eq!(r(1000).sin(), r(2) * r(500).sin() * r(500).cos());
    assert_eq!(sc(&q(1, 97)), one);
    // a fresh angle key starts at scale 1/97: certified (for the key 1 it may
    // not be, if coarser multiples of 1 were used first; see the README)
    assert!((s(5) * q(1, 97)).sin().is_certified());
    // nested: the argument sin(1) is not a polynomial; identities still hold
    let y = r(1).sin();
    assert_eq!(sc(&y), one);
    assert_eq!((r(2) * &y).sin(), r(2) * y.sin() * y.cos());
}

#[test]
fn hash_is_consistent_with_equality() {
    use std::collections::HashSet;
    let set: HashSet<Real> = [s(2) * s(3), s(6), r(1) / r(3), q(2, 6), Real::pi()].into_iter().collect();
    assert_eq!(set.len(), 3);
    assert!(set.contains(&(r(4) * r(1).atan())));
    assert!(set.contains(&s(6)));
    assert!(!set.contains(&(r(4) * q(1, 4).atan())));
}
