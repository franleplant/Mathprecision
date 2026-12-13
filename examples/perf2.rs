use mathprecision::{poly, lll, cr::CR};
use std::time::Instant;
fn main() {
    let p = poly::from_i64(&[-2,0,0,1]); // cbrt2
    let q = poly::from_i64(&[-3,0,1]);
    let t = Instant::now();
    let s = poly::sum_poly(&p, &q); eprintln!("sum deg {} {:?}", s.len()-1, t.elapsed());
    let t = Instant::now();
    let pp = poly::prod_poly(&s, &s); eprintln!("prod deg {} {:?} bits {}", pp.len()-1, t.elapsed(), pp.iter().map(|c| c.bits()).max().unwrap());
    let t = Instant::now();
    let d = mathprecision::modfactor::possible_factor_degrees(&pp); eprintln!("ddf {:?} {:?}", d, t.elapsed());
    let y = CR::from_int(2).ln().mul(&CR::from_rational(num_rational::BigRational::new(1.into(),3.into()))).exp().add(&CR::from_int(3).sqrt());
    let a = y.mul(&y);
    for prec in [500i64, 1000, 2000] {
      let t = Instant::now();
      let vals: Vec<_> = (0..=6).map(|i| a.powi(i).appr(-prec)).collect();
      let tv = t.elapsed();
      let c = lll::integer_relation(&vals); eprintln!("prec {prec} lll {:?} vals {:?} total {:?}", c, tv, t.elapsed());
    }
}
