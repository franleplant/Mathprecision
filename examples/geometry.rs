//! Exact geometric predicates.
//!
//! ```text
//! cargo run --release --example geometry
//! ```
//!
//! 1. The orientation test `orient(p, q, r)` (is `r` left of, right of, or on
//!    the line `pq`?) is the building block of convex hulls, triangulations and
//!    mesh generators.  Evaluated in `f64` near a line it returns inconsistent,
//!    wrong answers; exactly, it never does.
//! 2. Regular polygons: incidences that are true only exactly (concurrent
//!    diagonals, golden ratios) are proved, not estimated.
#![allow(clippy::suboptimal_flops, reason = "demonstrates naive f64 arithmetic on purpose")]

use mathprecision::Real;

type P = (Real, Real);

fn r(n: i64) -> Real {
    Real::from(n)
}

/// Sign of the cross product (q - p) × (r - p): +1 left turn, -1 right, 0 collinear.
fn orient(p: &P, q: &P, s: &P) -> i32 {
    ((&q.0 - &p.0) * (&s.1 - &p.1) - (&q.1 - &p.1) * (&s.0 - &p.0)).signum()
}

fn orient_f64(p: (f64, f64), q: (f64, f64), s: (f64, f64)) -> i32 {
    let d = (q.0 - p.0) * (s.1 - p.1) - (q.1 - p.1) * (s.0 - p.0);
    if d > 0.0 {
        1
    } else if d < 0.0 {
        -1
    } else {
        0
    }
}

const fn sym(o: i32) -> char {
    match o {
        1 => '+',
        -1 => '-',
        _ => '0',
    }
}

fn main() {
    // Kettner et al., "Classroom examples of robustness problems in geometric
    // computations": p = (0.5 + i·u, 0.5 + j·u) on a 24×24 grid of adjacent
    // doubles, against the line through (12, 12) and (24, 24).
    let u = f64::EPSILON / 2.0; // 2^-53
    let (q, s) = ((12.0, 12.0), (24.0, 24.0));
    let (qe, se) = ((r(12), r(12)), (r(24), r(24)));
    let n = 24;
    let mut wrong = 0;
    let mut rows_f = vec![];
    let mut rows_e = vec![];
    for j in (0..n).rev() {
        let (mut lf, mut le) = (String::new(), String::new());
        for i in 0..n {
            let p = (0.5 + f64::from(i) * u, 0.5 + f64::from(j) * u);
            let pe = (Real::from_f64(p.0).unwrap(), Real::from_f64(p.1).unwrap());
            let (of, oe) = (orient_f64(p, q, s), orient(&pe, &qe, &se));
            wrong += i32::from(of != oe);
            lf.push(sym(of));
            le.push(sym(oe));
        }
        rows_f.push(lf);
        rows_e.push(le);
    }
    println!("orient(p, (12,12), (24,24)) for p = (0.5 + i·2^-53, 0.5 + j·2^-53)\n");
    println!("{:<26}exact", "f64");
    for (a, b) in rows_f.iter().zip(&rows_e) {
        println!("{a}  {b}");
    }
    println!("\nf64 gets {wrong} of {} signs wrong; the exact predicate is a clean diagonal.", n * n);

    // ---- regular pentagon ------------------------------------------------
    let pi = Real::pi();
    let vertex = |k: i64| -> P {
        let a = r(2) * &pi * r(k) / r(5) + &pi / r(2);
        (a.cos(), a.sin())
    };
    let v: Vec<P> = (0..5).map(vertex).collect();
    let dist = |a: &P, b: &P| ((&a.0 - &b.0).powi(2).unwrap() + (&a.1 - &b.1).powi(2).unwrap()).sqrt().unwrap();
    let side = dist(&v[0], &v[1]);
    let diag = dist(&v[0], &v[2]);
    let phi = (r(1) + r(5).sqrt().unwrap()) / r(2);
    println!("\nRegular pentagon with vertices (cos(2πk/5 + π/2), sin(2πk/5 + π/2)):");
    println!("  side     = {side:.25}");
    println!("  diagonal = {diag:.25}");
    println!("  diagonal / side == φ exactly: {}", &diag / &side == phi);
    println!("  exact side: {}", side.symbolic());

    // intersection of diagonals v0v2 and v1v3, then a collinearity check
    let intersect = |a: &P, b: &P, c: &P, d: &P| -> P {
        let den = (&a.0 - &b.0) * (&c.1 - &d.1) - (&a.1 - &b.1) * (&c.0 - &d.0);
        let t = ((&a.0 - &c.0) * (&c.1 - &d.1) - (&a.1 - &c.1) * (&c.0 - &d.0)) / &den;
        (&a.0 + &t * (&b.0 - &a.0), &a.1 + &t * (&b.1 - &a.1))
    };
    let x = intersect(&v[0], &v[2], &v[1], &v[3]);
    let y = intersect(&v[1], &v[3], &v[2], &v[4]);
    println!("  pentagram point X = v0v2 ∩ v1v3 = ({:.15}, {:.15})", x.0, x.1);
    println!("  X lies on segment v0v2: orient = {}", orient(&v[0], &v[2], &x));
    println!("  |v1 X| / |X Y| == φ exactly: {}", dist(&v[1], &x) / dist(&x, &y) == phi);

    // ---- regular hexagon: the three long diagonals meet at the centre ------
    let h: Vec<P> = (0..6)
        .map(|k| {
            let a = &pi * r(k) / r(3) + r(1) / r(7); // rotated by an arbitrary 1/7 rad
            (a.cos(), a.sin())
        })
        .collect();
    let c = intersect(&h[0], &h[3], &h[1], &h[4]);
    println!("\nRegular hexagon rotated by 1/7 rad (coordinates are transcendental):");
    println!("  long diagonals v0v3 and v1v4 meet at ({:.3}, {:.3})", c.0, c.1);
    println!("  is it exactly the centre? {}", c.0.is_zero() && c.1.is_zero());
    println!("  does v2v5 pass through it? orient = {}", orient(&h[2], &h[5], &c));
}
