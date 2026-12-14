//! An exact calculator.
//!
//! ```text
//! cargo run --release --example calc -- "exp(pi*sqrt(163)) - 640320^3 - 744"
//! cargo run --release --example calc -- "sqrt(2)*sqrt(3) == sqrt(6)"
//! cargo run --release --example calc            # interactive: one expression per line
//! ```
//!
//! Numbers are exact decimals (`0.1` is one tenth).  Operators: `+ - * / ^`,
//! comparisons `== != < <= > >=`.  Constants: `pi`, `e`, `tau`, `phi`.
//! Functions: `sqrt cbrt root(x, n) exp ln log(x, b) log2 log10 sin cos tan
//! asin acos atan atan2(y, x) sinh cosh tanh asinh acosh atanh abs floor ceil
//! hypot(x, y) min max`.  Prefix a line with `:digits N` to change the number
//! of printed digits.

use mathprecision::{Error, Real};
use std::io::BufRead;
use std::time::Instant;

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Num(String),
    Ident(String),
    Op(&'static str),
}

fn tokenize(s: &str) -> Result<Vec<Tok>, String> {
    let ops = ["==", "!=", "<=", ">=", "<", ">", "+", "-", "*", "/", "^", "(", ")", ","];
    let b = s.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    'outer: while i < b.len() {
        let c = b[i] as char;
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_digit() || c == '.' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') {
                i += 1;
            }
            // exponent: 1e-3, 2E10
            if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
                let mut j = i + 1;
                if j < b.len() && (b[j] == b'+' || b[j] == b'-') {
                    j += 1;
                }
                if j < b.len() && b[j].is_ascii_digit() {
                    while j < b.len() && b[j].is_ascii_digit() {
                        j += 1;
                    }
                    i = j;
                }
            }
            out.push(Tok::Num(s[start..i].to_string()));
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Ident(s[start..i].to_string()));
            continue;
        }
        for op in ops {
            if s[i..].starts_with(op) {
                out.push(Tok::Op(op));
                i += op.len();
                continue 'outer;
            }
        }
        return Err(format!("unexpected character {c:?}"));
    }
    Ok(out)
}

/// The value of an expression: a number or a decided comparison.
enum Value {
    Num(Real),
    Bool(Result<bool, Error>),
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

type PResult<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "used as map_err(err)")]
fn err(e: Error) -> String {
    format!("{e}")
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }
    fn eat(&mut self, op: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Op(o)) if *o == op) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, op: &str) -> PResult<()> {
        if self.eat(op) { Ok(()) } else { Err(format!("expected '{op}'")) }
    }

    fn top(&mut self) -> PResult<Value> {
        let a = self.sum()?;
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if self.eat(op) {
                let b = self.sum()?;
                let ord = a.try_cmp(&b);
                let res = ord.map(|o| match op {
                    "==" => o.is_eq(),
                    "!=" => o.is_ne(),
                    "<=" => o.is_le(),
                    ">=" => o.is_ge(),
                    "<" => o.is_lt(),
                    _ => o.is_gt(),
                });
                return Ok(Value::Bool(res));
            }
        }
        Ok(Value::Num(a))
    }
    fn sum(&mut self) -> PResult<Real> {
        let mut a = self.term()?;
        loop {
            if self.eat("+") {
                a += self.term()?;
            } else if self.eat("-") {
                a -= self.term()?;
            } else {
                return Ok(a);
            }
        }
    }
    fn term(&mut self) -> PResult<Real> {
        let mut a = self.unary()?;
        loop {
            if self.eat("*") {
                a *= self.unary()?;
            } else if self.eat("/") {
                let b = self.unary()?;
                a = a.checked_div(&b).map_err(err)?;
            } else {
                return Ok(a);
            }
        }
    }
    fn unary(&mut self) -> PResult<Real> {
        if self.eat("-") {
            return Ok(-self.unary()?);
        }
        if self.eat("+") {
            return self.unary();
        }
        let base = self.atom()?;
        if self.eat("^") {
            let e = self.unary()?;
            return base.pow(&e).map_err(err);
        }
        Ok(base)
    }
    fn args(&mut self) -> PResult<Vec<Real>> {
        self.expect("(")?;
        let mut v = vec![self.sum()?];
        while self.eat(",") {
            v.push(self.sum()?);
        }
        self.expect(")")?;
        Ok(v)
    }
    fn atom(&mut self) -> PResult<Real> {
        match self.peek().cloned() {
            Some(Tok::Num(n)) => {
                self.pos += 1;
                n.parse::<Real>().map_err(|_| format!("bad number {n}"))
            }
            Some(Tok::Op("(")) => {
                self.pos += 1;
                let v = self.sum()?;
                self.expect(")")?;
                Ok(v)
            }
            Some(Tok::Ident(name)) => {
                self.pos += 1;
                if !matches!(self.peek(), Some(Tok::Op("("))) {
                    return match name.as_str() {
                        "pi" => Ok(Real::pi()),
                        "e" => Ok(Real::e()),
                        "tau" => Ok(Real::tau()),
                        "phi" => Ok((Real::one() + Real::from(5).sqrt().map_err(err)?) / Real::from(2)),
                        _ => Err(format!("unknown constant {name}")),
                    };
                }
                let a = self.args()?;
                call(&name, &a)
            }
            other => Err(format!("unexpected {other:?}")),
        }
    }
}

fn call(name: &str, a: &[Real]) -> PResult<Real> {
    let one = |f: &dyn Fn(&Real) -> mathprecision::Result<Real>| -> PResult<Real> {
        match a {
            [x] => f(x).map_err(err),
            _ => Err(format!("{name} takes one argument")),
        }
    };
    let two = |f: &dyn Fn(&Real, &Real) -> mathprecision::Result<Real>| -> PResult<Real> {
        match a {
            [x, y] => f(x, y).map_err(err),
            _ => Err(format!("{name} takes two arguments")),
        }
    };
    match name {
        "sqrt" => one(&Real::sqrt),
        "cbrt" => one(&|x| Ok(x.cbrt())),
        "root" => two(&|x, n| {
            let n = n.to_rational().and_then(|q| u32::try_from(q.to_integer()).ok()).ok_or(Error::Parse)?;
            x.nth_root(n)
        }),
        "exp" => one(&|x| Ok(x.exp())),
        "log" if a.len() == 2 => two(&Real::log),
        "ln" | "log" => one(&Real::ln),
        "log2" => one(&Real::log2),
        "log10" => one(&Real::log10),
        "sin" => one(&|x| Ok(x.sin())),
        "cos" => one(&|x| Ok(x.cos())),
        "tan" => one(&Real::tan),
        "asin" => one(&Real::asin),
        "acos" => one(&Real::acos),
        "atan" => one(&|x| Ok(x.atan())),
        "atan2" => two(&|y, x| y.atan2(x)),
        "sinh" => one(&|x| Ok(x.sinh())),
        "cosh" => one(&|x| Ok(x.cosh())),
        "tanh" => one(&|x| Ok(x.tanh())),
        "asinh" => one(&|x| Ok(x.asinh())),
        "acosh" => one(&Real::acosh),
        "atanh" => one(&Real::atanh),
        // the try_ forms: an undecidable sign or comparison is reported, not a panic
        "abs" => one(&|x| Ok(if x.try_signum()? < 0 { -x } else { x.clone() })),
        "floor" => one(&|x| x.try_floor().map(Real::from)),
        "ceil" => one(&|x| (-x).try_floor().map(|f| Real::from(-f))),
        "hypot" => two(&Real::hypot),
        "min" => two(&|x, y| Ok(if x.try_cmp(y)?.is_le() { x.clone() } else { y.clone() })),
        "max" => two(&|x, y| Ok(if x.try_cmp(y)?.is_ge() { x.clone() } else { y.clone() })),
        _ => Err(format!("unknown function {name}")),
    }
}

fn eval(line: &str, digits: usize) {
    let t = Instant::now();
    let toks = match tokenize(line) {
        Ok(t) => t,
        Err(e) => return println!("  error: {e}"),
    };
    let mut p = Parser { toks, pos: 0 };
    let v = match p.top() {
        Ok(v) if p.pos == p.toks.len() => v,
        Ok(_) => return println!("  error: unexpected trailing input"),
        Err(e) => return println!("  error: {e}"),
    };
    match v {
        Value::Bool(Ok(b)) => println!("  {b}   (decided exactly in {:.1?})", t.elapsed()),
        Value::Bool(Err(e)) => println!("  undecided: {e}"),
        Value::Num(x) => {
            let form = x.symbolic();
            let form = if form.chars().count() > 160 {
                format!("{}…", form.chars().take(160).collect::<String>())
            } else {
                form
            };
            println!("  = {x:.digits$}");
            println!("  ≈ {x:.digits$e}");
            match x.try_to_f64() {
                Ok(f) => println!("  f64 (correctly rounded): {f:e}"),
                Err(e) => println!("  f64: {e}"),
            }
            println!("  exact form: {form}");
            println!(
                "  {}   ({:.1?})",
                if x.is_rational() {
                    "rational"
                } else if x.is_algebraic() {
                    "algebraic (irrational)"
                } else if x.is_certified() {
                    "transcendental, certified (exact comparisons always terminate)"
                } else {
                    "outside the certified class (comparisons are still sound)"
                },
                t.elapsed()
            );
        }
    }
}

fn main() {
    let mut digits = 30;
    let args: Vec<String> = std::env::args().skip(1).collect();
    if !args.is_empty() {
        let line = args.join(" ");
        println!("> {line}");
        eval(&line, digits);
        return;
    }
    println!("exact calculator: type an expression, e.g. sqrt(2)^2 == 2, or :digits 50");
    for line in std::io::stdin().lock().lines() {
        let Ok(line) = line else { break };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(n) = line.strip_prefix(":digits") {
            match n.trim().parse() {
                Ok(n) => digits = n,
                Err(_) => println!("  usage: :digits N"),
            }
            continue;
        }
        eval(line, digits);
    }
}
