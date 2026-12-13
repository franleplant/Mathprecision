use mathprecision::poly::*;
fn main(){
  let a = from_i64(&[0,108,0,0,0,0,0,1]);
  let s = sturm(&a); eprintln!("{:?}", s);
}
