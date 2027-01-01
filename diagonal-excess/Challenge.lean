/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Covering arrays on the diagonal `k = t + 2`: excess of order `q^(t−1)`

Statement file of the project `diagonal-excess`. It imports only Mathlib. The proofs are in
`Solution.lean`, the folder `DiagonalExcess/` and the folder `Can464/` (copied from
`Justus42/open-conjecture-targets`, see `README.md`); the definitions below are repeated word for
word in `DiagonalExcess/Defs.lean` (checked by `tools/compare_statements.py`).

Source: `Justus42/covering-arrays-theory`, `docs/fernziel/R3_DIAGONALE.md` ((D1), (D2)),
`docs/fernziel/R3_DIAGONALE_ZWISCHENBEREICH_DOT.md` (Nr. 313), `docs/fernziel/R3_RANG_ALLGEMEIN.md`
(RA1, RA2) and the build plan `docs/fernziel/EINREICHUNG_CA_SCHRANKEN_BAUPLAN_OPUS.md`, §1.2,
entry D, stage 1 (D1–D5).

## The objects

* A **covering array** `CA(N; t, k, q)` is a list of `N` rows, each a word of length `k` over the
  alphabet `Fin q`, such that for every set `T` of exactly `t` columns and every assignment
  `u : T → Fin q` some row agrees with `u` on all columns of `T` (`IsCoveringArray`). Rows are
  given as a function `A : Fin N → Fin k → Fin q`; two indices may carry the same word, so
  **repeated rows are allowed**, and `N` counts indices.
* `N − q^t` is the **excess** of the array over `q^t`; it is stated in `ℤ` or `ℚ`, never
  truncated at `0`.
* `lhsB2 t q x` and `dB2 t q` are the two sides of inequality (1) of Satz B2, with `u = t + 1`,
  `s = q − 1`, `J = C(u, 2)`, `y = ⌊x/q⌋`, `r = y mod s` (integer floor division and
  non-negative remainder). `fB2 q t` is the closed form `f_q(t) = (q − 1)(u − q)/(q J + u − q)`.

## Statements

* (D1) `b2_bound`: Satz B2, `q · lhsB2(N − q^t) ≥ dB2` for every `CA(N; t, t + 2, q)`, `t ≥ q ≥ 2`;
  `lhsB2_strictMonoOn`: its left side is strictly increasing on `x ≥ 0`.
* (D2) `excess_ge_fB2`: `(N − q^t)/q^t ≥ f_q(t)`; `fB2_le_max`, `fB2_at_max`: the maximum of
  `f_q(t)` over `t ≥ q` is `(q − 1)/(2q² − q + 1)`, attained at `t = 2q − 2` and `t = 2q − 1`.
* (D3) `lower_bound`: for `q ≥ 2`, `r ≥ 2`, `t ≥ 2q − 2`, every `CA(N; t, t + r, q)` has
  `(2q² − q + 1)(N − q^t) ≥ (q − 1) q^t`, so the excess is at least `(1/2 − o(1)) q^(t−1)`.
* (D4) `excess_ge_middle`: for `q ≥ 3`, `q ≤ t ≤ 2q − 2`, `(N − q^t)/q^t ≥ (t − q + 1)/(3q²)`.
* (D5) `upper_bound`, `upper_bound_explicit`: for `q = s + 1` with a finite field of order `s` and
  `r ≥ 1` there is a `CA(N; t, t + r, q)` with
  `N − q^t ≤ q^t ((1 + 1/s)^r s/(s − 1) − 1)`; so on `q = s + 1` the order `q^(t−1)` of (D3) is
  attained up to a constant factor.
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

/-- **(D1) Satz B2, inequality (1).** Let `t ≥ q ≥ 2` and `k = t + 2`. Every `CA(N; t, t + 2, q)`,
repeated rows allowed, satisfies `q ^ t ≤ N`, and with `x = N − q ^ t` (an integer `≥ 0`)
`D ≤ q * (t x + (q J − n s) y − J r (s − r))` (`lhsB2`, `dB2`). -/
theorem b2_bound :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) := by
  sorry

/-- **(D1) Satz B2, monotonicity.** For `t ≥ q ≥ 2` the left-hand side of (1) is strictly
increasing on the integers `x ≥ 0`. -/
theorem lhsB2_strictMonoOn :
  ∀ (t q : ℕ), 2 ≤ q → q ≤ t → StrictMonoOn (lhsB2 t q) (Set.Ici 0) := by
  sorry

/-- **(D2) Closed form.** For `t ≥ q ≥ 2` every `CA(N; t, t + 2, q)` has relative excess at least
`f_q(t)`: `(N − q^t)/q^t ≥ (q − 1)(t + 1 − q)/(q C(t + 1, 2) + t + 1 − q)`. -/
theorem excess_ge_fB2 :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A → fB2 q t ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t := by
  sorry

/-- **(D2) Maximum of the closed form.** For `t ≥ q ≥ 2`, `f_q(t) ≤ (q − 1)/(2q² − q + 1)`. -/
theorem fB2_le_max :
  ∀ (q t : ℕ), 2 ≤ q → q ≤ t → fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) := by
  sorry

/-- **(D2) The maximum is attained** at `t = 2q − 2` and at `t = 2q − 1`. -/
theorem fB2_at_max :
  ∀ (q : ℕ), 2 ≤ q →
    fB2 q (2 * q - 2) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) ∧
      fB2 q (2 * q - 1) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) := by
  sorry

/-- **(D3) Lower bound (L1).** Let `q ≥ 2`, `r ≥ 2`, `t ≥ 2q − 2`. Every `CA(N; t, t + r, q)`
satisfies, in `ℤ`, `(2q² − q + 1) · (N − q^t) ≥ q^t · (q − 1)`. -/
theorem lower_bound :
  ∀ (q r t N : ℕ), 2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →
    ∀ A : Fin N → Fin (t + r) → Fin q, IsCoveringArray N t (t + r) q A →
      (q : ℤ) ^ t * ((q : ℤ) - 1) ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t) := by
  sorry

/-- **(D4) The window `q ≤ t ≤ 2q − 2`.** For `q ≥ 3` and `q ≤ t ≤ 2q − 2` every
`CA(N; t, t + 2, q)` satisfies `(N − q^t)/q^t ≥ (t − q + 1)/(3q²)`. -/
theorem excess_ge_middle :
  ∀ (q t N : ℕ), 3 ≤ q → q ≤ t → t ≤ 2 * q - 2 → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      ((t : ℚ) - q + 1) / (3 * (q : ℚ) ^ 2) ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t := by
  sorry

/-- **(D5) Upper bound (L2).** Let `K` be a finite field with `|K| = s`, `q = s + 1`, `r ≥ 1`,
`n = t + r`, `D = t + 2r − 1`. There are `N` and a `CA(N; t, t + r, q)` with
`N · s^(D n) + q^n · ∏_{j<n} (s^D − s^j) ≤ q^n · s^(D n)`. -/
theorem upper_bound :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      N * s ^ ((t + 2 * r - 1) * (t + r))
          + q ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))
        ≤ q ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r)) := by
  sorry

/-- **(D5) Upper bound, explicit (L3).** Same setting as `upper_bound`. There are `N` and a
`CA(N; t, t + r, q)` with, in `ℚ`, `N − q^t ≤ q^t · ((1 + 1/s)^r · s/(s − 1) − 1)`. -/
theorem upper_bound_explicit :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      (N : ℚ) - (q : ℚ) ^ t ≤
        (q : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1) := by
  sorry

end DiagonalExcess
