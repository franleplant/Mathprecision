# mathprecision

Exact real arithmetic for Rust: numbers are kept as exact symbolic values
plus a lazily refined approximation. You can always ask for more digits, and
**comparison, equality, printing and rounding to `f64` are exact**.

```rust
use mathprecision::Real;

let r = |n: i64| Real::from(n);

// 0.1 + 0.2 really is 0.3
let x = Real::rational(1, 10) + Real::rational(2, 10);
assert_eq!(x, Real::rational(3, 10));
assert_eq!(x.to_f64(), 0.3);

// Ramanujan's constant e^(π√163) is not an integer, and we can prove it
let ram = (Real::pi() * r(163).sqrt().unwrap()).exp();
assert_eq!(ram.floor().to_string(), "262537412640768743");
assert_eq!(ram.to_decimal(15), "262537412640768743.999999999999250");

// identities are decided exactly, not checked with a tolerance
let s1 = r(1).sin();
let c1 = r(1).cos();
assert_eq!(&s1 * &s1 + &c1 * &c1, Real::one());
let machin = r(4) * Real::rational(1, 5).atan() - Real::rational(1, 239).atan();
assert_eq!(machin * r(4), Real::pi());
assert_eq!((r(5) + r(2) * r(6).sqrt().unwrap()).sqrt().unwrap(),
           r(2).sqrt().unwrap() + r(3).sqrt().unwrap());
assert!(Real::e().pow(&Real::pi()).unwrap() > Real::pi().pow(&Real::e()).unwrap());

// correctly rounded output
assert_eq!(format!("{:.20}", Real::pi()), "3.14159265358979323846");
assert_eq!(r(10).powi(22).unwrap().sin().to_f64(), -0.8522008497671888);
```

## The guarantee, stated carefully

Every answer the library gives is **correct, unconditionally**. Equality is
only reported when it holds formally, and an inequality is only reported once
a rigorous interval approximation has separated the two sides.

What depends on **Schanuel's conjecture** is *termination*: the guarantee
that, for the values the library classes as *certified*, it always gives an
answer. Schanuel's conjecture is a long-standing open problem in
transcendental number theory. A proof has been reported (this project was
prompted by that report), but the library does not rely on it being correct.
If the conjecture were false, the library would at worst loop forever on some
comparison. It would never give a wrong answer.

For values outside the certified class (see below), comparisons that cannot be
settled within `uncertified_limit()` bits of precision (default 2048) return
`Err(Error::Undecidable)` instead of looping. `PartialEq` and `PartialOrd`
panic in that case. Use the `try_*` methods if you work with such values.

## What is exact

A `Real` is an element of the field

```text
Q̄_R(g_1, …, g_N)
```

that is, rational functions in *generators* `g_i` whose coefficients are real
algebraic numbers, together with a cached constructive-real approximation.

- **Real algebraic numbers.** Each one is stored as a squarefree integer
  polynomial plus an isolating approximation. Sums and products use
  resultants. Minimal polynomials come from integral LLL with modular-factoring
  degree pruning, and each candidate factor is checked exactly with gcds and
  Sturm sequences. Quadratic irrationals have closed-form fast paths. Any root
  of any integer polynomial is available (`Real::roots_of`).
- **Transcendental generators.** These are `π`, `log p` for primes `p`,
  `exp(key)` for each independent exponent coordinate, `log` of generators,
  and `tan(θ/2n)` for each independent trigonometric angle. Arguments of
  Gaussian primes, `arg(c + di)`, are used to evaluate `atan` of rationals.
- **Rewrite rules** keep the representation canonical enough that
  `exp(log x) = x`, `log(exp x) = x`, `exp(a)·exp(-a) = 1`, `(√x)² = x`, the
  trigonometric addition formulas, and Machin-type identities all hold
  formally.

### Why comparisons terminate (under Schanuel)

Each certified generator `g` has a *witness* `x_g`: both `x_g` and `exp(x_g)`
lie in the field. For example, `π` has witness `iπ` (`e^{iπ} = -1`), `log p`
has witness `log p`, `exp(R)` has witness `R`, and `tan(θ/2n)` has witness
`iθ/n`. Schanuel's conjecture then implies that the generators are
algebraically independent over `Q̄` exactly when their witnesses are linearly
independent over `Q`. The registry in `src/gens.rs` maintains that linear
independence by construction: there is one generator per `Q`-independent
coordinate key, and dependent combinations are rewritten into existing
generators.

So a value whose numerator is formally nonzero over certified generators is
truly nonzero. Refining its approximation must eventually determine its sign.
Formal zero is detected exactly.

### Uncertified values

Some values stay sound but are not covered by the termination argument, for
example `log(1 + π)`, `exp` of a non-polynomial, `√(1 + π)`, or `sin` of
arguments too complicated for the angle machinery. These values are
**uncertified**: arithmetic with them is still exact, and simple identities
such as `exp(log(1 + π)) = 1 + π` still hold formally. A comparison that does
not reduce to formal zero, though, is attempted only up to the precision limit.
`Real::is_certified()` tells you which kind you have.

## API overview

| Area            | Functions |
|-----------------|-----------|
| construction    | `Real::from(i64 / BigInt / BigRational)`, `rational`, `pi`, `e`, `from_f64` (exact), `roots_of`, `roots_of_poly`, `str::parse` (`"1.25e-3"`, `"22/7"`) |
| arithmetic      | `+ - * /` on owned values and references (also with `i64`), `checked_div`, `recip`, `powi`, `pow_rational`, `pow`, `nth_root`, `sqrt`, `cbrt`, `abs`, `Sum`, `Product` |
| transcendental  | `exp`, `ln`, `log`, `log2`, `log10`, `sin`, `cos`, `tan`, `atan`, `asin`, `acos`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh` |
| comparison      | `==`, `<`, …, `try_eq`, `try_cmp`, `try_signum`, `signum`, `is_zero`, `max`, `min`, `floor`, `ceil`, `try_floor` |
| inspection      | `is_rational`, `to_rational`, `is_algebraic`, `algebraic_polynomial`, `is_certified`, `symbolic`, `approx(bits)` |
| output          | `to_f64`, `to_f32` (correctly rounded, half to even), `Display` (`{}`, `{:.N}`; exact for terminating decimals), `to_decimal(n)`, `to_scientific(n)`, `Debug` (symbolic form with approximation) |

Errors are `Error::{DivisionByZero, Domain, Undecidable, Parse}`.

## Limitations

- Performance is that of exact symbolic computation. Simple expressions take
  microseconds to milliseconds, but deeply nested expressions with many
  independent transcendental generators can take much longer, because
  resultants and polynomial degrees grow.
- Rational functions are not reduced by a multivariate gcd, so common factors
  are cancelled only when they are monomials or constants.
- Exponents and angles are split into coordinates only when their algebraic
  coefficients are rational or quadratic irrationals. Anything else becomes an
  uncertified generator.
- Multiple-angle expansions are capped, so `sin(q·θ)` needs a small
  denominator for `q`. Beyond the cap the value becomes uncertified.
- `exp` of arguments larger than about `10^15` in magnitude is not supported.

## Layout

| File | Contents |
|------|----------|
| `src/cr.rs` | constructive reals: lazily refined dyadic approximations |
| `src/poly.rs` | integer polynomials, Sturm sequences, resultants, root isolation |
| `src/algebraic.rs` | real algebraic numbers |
| `src/lll.rs`, `src/modfactor.rs` | minimal-polynomial reduction |
| `src/field.rs` | Laurent/Puiseux monomials, polynomials, fractions over `Q̄_R` |
| `src/gens.rs` | the generator registry: exp/log/trig rewriting and certification |
| `src/float.rs` | exact rounding to `f64` and decimal strings |
| `src/real.rs` | the public `Real` type |

## Testing

`cargo test --release` runs unit tests, exact-identity tests, trigonometry
tests and randomized property tests (laws checked *exactly*).
`examples/verify_dump.rs` prints 74 values to 120 digits for comparison
against an independent arbitrary-precision library. All of them have been
checked to agree, both the 120-digit decimals and the correctly rounded
`f64`s. `examples/fz.rs` is a configurable fuzz driver
(`cargo run --release --example fz -- <seed> <count> <depth>`).
