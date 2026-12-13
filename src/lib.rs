//! See README.md.
#![doc = include_str!("../README.md")]

pub mod algebraic;
pub mod cr;
pub mod field;
pub mod float;
pub mod gens;
pub mod lll;
pub mod modfactor;
pub mod ntheory;
pub mod poly;
mod real;

pub use real::{Error, Real, Result};

use std::sync::atomic::{AtomicU64, Ordering};

static UNCERTIFIED_LIMIT: AtomicU64 = AtomicU64::new(2048);

/// Precision (in bits) up to which values involving *uncertified* generators
/// (e.g. `sin(1)`) are refined before a comparison is reported as
/// [`Error::Undecidable`].  Certified values are never limited.
#[must_use]
pub fn uncertified_limit() -> u64 {
    UNCERTIFIED_LIMIT.load(Ordering::Relaxed)
}

/// Set the precision limit for uncertified values (see [`uncertified_limit`]).
pub fn set_uncertified_limit(bits: u64) {
    UNCERTIFIED_LIMIT.store(bits, Ordering::Relaxed);
}
