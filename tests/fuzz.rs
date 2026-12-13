// Randomized exactness checks: algebraic laws must hold *exactly* (as
// decided by the library), and numerical values must agree with f64
// evaluation of the same expression tree.

use mathprecision::Real;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Random value together with an f64 shadow.
fn make(rng: &mut Rng, depth: u32) -> (Real, f64) {
    if depth == 0 || rng.below(4) == 0 {
        return match rng.below(6) {
            0 => (Real::pi(), std::f64::consts::PI),
            1 => (Real::e(), std::f64::consts::E),
            2 => {
                let n = rng.below(7) as i64 + 2;
                (Real::from(n).ln().unwrap(), (n as f64).ln())
            }
            3 => {
                let n = rng.below(6) as i64 + 2;
                (Real::from(n).sqrt().unwrap(), (n as f64).sqrt())
            }
            _ => {
                let n = rng.below(9) as i64 - 4;
                let d = rng.below(3) as i64 + 1;
                (Real::rational(n, d), n as f64 / d as f64)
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
        0 => (a + b, fa + fb),
        1 => (a - b, fa - fb),
        2 => (a * b, fa * fb),
        3 if !b.is_zero() && fb.abs() > 1e-3 => (a / b, fa / fb),
        4 if fa.abs() < 4.0 => (a.exp(), fa.exp()),
        5 if fa > 1e-3 => (a.ln().unwrap(), fa.ln()),
        6 if fa > 1e-3 => (a.sqrt().unwrap(), fa.sqrt()),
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
