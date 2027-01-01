/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Definitions

The definitions of `Challenge.lean`, word for word (checked by `tools/compare_statements.py`). The
proof library imports this file, never `Challenge.lean`. `IsCoveringArray`, `lhsB2` and `dB2` also
have the same text as `Can464.IsCoveringArray`, `Can464.lhsB2` and `Can464.dB2` of the copied
`Can464/Challenge.lean`; `DiagonalExcess/Main.lean` checks this with `Iff.rfl` and `rfl`.
-/

@[expose] public section

namespace DiagonalExcess

universe u

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. For every set `T` of `t` columns and every
`u : T → Fin q` there is a row `i` with `A i c = u c` for all columns `c ∈ T`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- The left-hand side of inequality (1) of B2, as a function of the integer `x`:
with `n = t + 1`, `s = q − 1`, `J = C(n, 2)`, `y = ⌊x / q⌋`, `r = y mod s`,

  `t x + (q J − n s) y − J r (s − r)`. -/
def lhsB2 (t q : ℕ) (x : ℤ) : ℤ :=
  let n : ℤ := (t : ℤ) + 1
  let s : ℤ := (q : ℤ) - 1
  let J : ℤ := ((t + 1).choose 2 : ℕ)
  let y : ℤ := x / (q : ℤ)
  let r : ℤ := y % s
  (t : ℤ) * x + ((q : ℤ) * J - n * s) * y - J * r * (s - r)

/-- The number `D = q ^ t s (n − q)` of B2, with `n = t + 1`, `s = q − 1`. -/
def dB2 (t q : ℕ) : ℤ :=
  (q : ℤ) ^ t * ((q : ℤ) - 1) * (((t : ℤ) + 1) - (q : ℤ))

/-- The closed form `f_q(t) = (q − 1)(u − q) / (q C(u, 2) + u − q)` of B2, with `u = t + 1`
(`R3_DIAGONALE.md`, (D2)). -/
def fB2 (q t : ℕ) : ℚ :=
  ((q : ℚ) - 1) * ((t : ℚ) + 1 - q) / ((q : ℚ) * ((t + 1).choose 2 : ℕ) + (t : ℚ) + 1 - q)

end DiagonalExcess
