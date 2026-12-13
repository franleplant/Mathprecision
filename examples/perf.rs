//! Timing of exact algebraic-number arithmetic (degree growth of powers).

use mathprecision::Real;
use std::time::Instant;
fn main() {
    let r = |n: i64| Real::from(n);
    let t = Instant::now();
    let x = r(2).sqrt().unwrap() + r(3).sqrt().unwrap();
    let mut p = Real::one();
    for i in 1..=5 {
        p = &p * &x;
        eprintln!("pow {i}: deg {} {:?}", p.algebraic_polynomial().unwrap().len() - 1, t.elapsed());
    }
    let y = r(2).cbrt() + r(3).sqrt().unwrap();
    let z = &y * &y - &y;
    eprintln!("z deg {} {:?}", z.algebraic_polynomial().unwrap().len() - 1, t.elapsed());
}
