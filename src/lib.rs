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

pub use real::{Error, MAX_DECIMAL_EXPONENT, MAX_POWI_EXPONENT, Real, Result};

use std::sync::atomic::{AtomicU64, Ordering};

static UNCERTIFIED_LIMIT: AtomicU64 = AtomicU64::new(2048);

/// Precision (in bits) up to which values involving *uncertified* generators
/// (e.g. `ln(1 + π)`) are refined before a comparison is reported as
/// [`Error::Undecidable`].  Certified values are never limited.
#[must_use]
pub fn uncertified_limit() -> u64 {
    UNCERTIFIED_LIMIT.load(Ordering::Relaxed)
}

/// Set the precision limit for uncertified values (see [`uncertified_limit`]).
pub fn set_uncertified_limit(bits: u64) {
    UNCERTIFIED_LIMIT.store(bits, Ordering::Relaxed);
}

/// Expression trees deeper than this are evaluated on a dedicated thread
/// with a large stack (see [`with_big_stack`]).
pub(crate) const DEEP_RECURSION: u32 = 200;

thread_local! {
    static ON_BIG_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` on a thread with a 1 GiB stack (virtual memory, committed only as
/// used), unless already on one.  Recursive evaluation of very deep
/// expression trees then cannot overflow the caller's stack.
pub(crate) fn with_big_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    if on_big_stack() {
        return f();
    }
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                ON_BIG_STACK.with(|c| c.set(true));
                f()
            })
            .expect("spawning an evaluation thread")
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// Whether the current thread is a big-stack evaluation thread.
pub(crate) fn on_big_stack() -> bool {
    ON_BIG_STACK.with(std::cell::Cell::get)
}
