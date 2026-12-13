//! Randomized exactness checks: algebraic laws must hold *exactly* (as
//! decided by the library), and numerical values must agree with f64
//! evaluation of the same expression tree.
//!
//! Also used as a module by `examples/fz.rs`.

use mathprecision::Real;

/// Deterministic 64-bit LCG; the state is the seed.
pub struct Rng(pub u64);
impl Rng {
    /// Next 31-bit output.
    pub const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    /// Uniform-ish value in `0..n`.
    pub const fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// `below(n)` as an `i32` (`n` is always tiny here).
    fn small(&mut self, n: u64) -> i32 {
        i32::try_from(self.below(n)).expect("value below a tiny bound fits in i32")
    }
}

/// Random value together with an f64 shadow.
///
/// # Panics
///
/// Panics only if the library wrongly rejects `ln`, `sqrt` or division on
/// operands the generator has checked to be valid (that is a bug it reports).
pub fn make(rng: &mut Rng, depth: u32) -> (Real, f64) {
    if depth == 0 || rng.below(4) == 0 {
        return match rng.below(6) {
            0 => (Real::pi(), std::f64::consts::PI),
            1 => (Real::e(), std::f64::consts::E),
            2 => {
                let n = rng.small(7) + 2;
                (Real::from(n).ln().unwrap(), f64::from(n).ln())
            }
            3 => {
                let n = rng.small(6) + 2;
                (Real::from(n).sqrt().unwrap(), f64::from(n).sqrt())
            }
            _ => {
                let n = rng.small(9) - 4;
                let d = rng.small(3) + 1;
                (Real::rational(n, d), f64::from(n) / f64::from(d))
            }
        };
    }
    let (a, fa) = make(rng, depth - 1);
    let (b, fb) = make(rng, depth - 1);
    let t0 = std::time::Instant::now();
    let op = rng.below(7);
    let res = make_op(op, &a, fa, &b, fb);
    if std::env::var("FZ_TRACE").is_ok() && t0.elapsed().as_secs_f64() > 0.5 {
        eprintln!("slow op {op} ({:?}) a={a:?} b={b:?}", t0.elapsed());
    }
    res
}

fn make_op(op: u64, a: &Real, fa: f64, b: &Real, fb: f64) -> (Real, f64) {
    match op {
        1 => (a - b, fa - fb),
        2 => (a * b, fa * fb),
        3 if !b.is_zero() && fb.abs() > 1e-3 => (a / b, fa / fb),
        4 if fa.abs() < 4.0 => (a.exp(), fa.exp()),
        5 if fa > 1e-3 => (a.ln().unwrap(), fa.ln()),
        6 if fa > 1e-3 => (a.sqrt().unwrap(), fa.sqrt()),
        // op 0, and ops whose precondition fails: addition
        _ => (a + b, fa + fb),
    }
}

#[cfg_attr(test, test)]
#[allow(dead_code)]
fn random_laws_hold_exactly() {
    let mut rng = Rng(12345);
    for _ in 0..150 {
        let (a, fa) = make(&mut rng, 2);
        let (b, fb) = make(&mut rng, 2);
        // numerical agreement with the f64 shadow
        let va = a.to_f64();
        assert!((va - fa).abs() <= 1e-9 * fa.abs().max(1.0), "{a:?} {va} vs {fa}");
        let _ = fb;
        // exact laws
        assert!(((&a + &b) - &b - &a).is_zero(), "{a:?} {b:?}");
        assert_eq!(&(&a + &b) - &b, a);
        if !b.is_zero() {
            assert_eq!(&(&a * &b) / &b, a);
        }
        assert_eq!((&a - &b).signum(), -(&b - &a).signum());
        // trichotomy with consistent ordering
        let ord = a.partial_cmp(&b).unwrap();
        let vb = b.to_f64();
        if (va - vb).abs() > 1e-9 * va.abs().max(1.0) {
            assert_eq!(Some(ord), va.partial_cmp(&vb));
        }
        if a.signum() > 0 {
            assert_eq!(a.ln().unwrap().exp(), a);
            assert_eq!(a.sqrt().unwrap().powi(2).unwrap(), a);
        }
        assert_eq!(a.exp().ln().unwrap(), a);
        assert_eq!(a.exp() * (-&a).exp(), Real::one());
    }
}

fn trig_leaf(rng: &mut Rng) -> (Real, f64) {
    match rng.below(6) {
        0 => {
            let n = rng.small(7) - 3;
            let d = rng.small(4) + 1;
            (Real::rational(n, d), f64::from(n) / f64::from(d))
        }
        1 => {
            let n = rng.small(5) - 2;
            let d = rng.small(6) + 1;
            (Real::pi() * Real::rational(n, d), std::f64::consts::PI * f64::from(n) / f64::from(d))
        }
        2 => (Real::from(2).sqrt().unwrap(), 2f64.sqrt()),
        3 => (Real::from(2).ln().unwrap(), 2f64.ln()),
        4 => (Real::e(), std::f64::consts::E),
        _ => (Real::one(), 1.0),
    }
}

#[cfg_attr(test, test)]
#[allow(dead_code)]
fn random_trig_identities() {
    let mut rng = Rng(777);
    for _ in 0..60 {
        let (a, fa) = trig_leaf(&mut rng);
        let (b, fb) = trig_leaf(&mut rng);
        let (sa, ca, sb, cb) = (a.sin(), a.cos(), b.sin(), b.cos());
        assert!((sa.to_f64() - fa.sin()).abs() < 1e-12 && (cb.to_f64() - fb.cos()).abs() < 1e-12);
        assert_eq!(&sa * &sa + &ca * &ca, Real::one(), "a={a:?}");
        let s = &a + &b;
        assert_eq!(s.sin(), &sa * &cb + &ca * &sb, "a={a:?} b={b:?}");
        assert_eq!(s.cos(), &ca * &cb - &sa * &sb, "a={a:?} b={b:?}");
        let two_a = &a * Real::from(2);
        assert_eq!(two_a.cos(), Real::one() - Real::from(2) * &sa * &sa, "a={a:?}");
        // ordering agrees with floating point when clearly separated
        if (fa.sin() - fb.cos()).abs() > 1e-9 {
            assert_eq!(sa.partial_cmp(&cb), fa.sin().partial_cmp(&fb.cos()));
        }
    }
}
