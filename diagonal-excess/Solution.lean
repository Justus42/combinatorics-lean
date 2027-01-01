/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import DiagonalExcess.Main

/-!
# Solution

Each theorem below has exactly the statement of the theorem of the same name in `Challenge.lean`,
built on the definitions of `DiagonalExcess/Defs.lean` (word for word those of `Challenge.lean`).
The proofs are in `DiagonalExcess/Main.lean`, which binds the copied proofs of `Can464/` (D1, D3,
D5) and the new proofs of `DiagonalExcess/Closed.lean` (D2, D4).
-/

@[expose] public section

namespace DiagonalExcess

universe u

/-- **(D1) Satz B2, inequality (1).** Let `t ≥ q ≥ 2` and `k = t + 2`. Every `CA(N; t, t + 2, q)`,
repeated rows allowed, satisfies `q ^ t ≤ N`, and with `x = N − q ^ t` (an integer `≥ 0`)
`D ≤ q * (t x + (q J − n s) y − J r (s − r))` (`lhsB2`, `dB2`). -/
theorem b2_bound :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) :=
  b2_bound_proof

/-- **(D1) Satz B2, monotonicity.** For `t ≥ q ≥ 2` the left-hand side of (1) is strictly
increasing on the integers `x ≥ 0`. -/
theorem lhsB2_strictMonoOn :
  ∀ (t q : ℕ), 2 ≤ q → q ≤ t → StrictMonoOn (lhsB2 t q) (Set.Ici 0) :=
  lhsB2_strictMonoOn_proof

/-- **(D2) Closed form.** For `t ≥ q ≥ 2` every `CA(N; t, t + 2, q)` has relative excess at least
`f_q(t)`: `(N − q^t)/q^t ≥ (q − 1)(t + 1 − q)/(q C(t + 1, 2) + t + 1 − q)`. -/
theorem excess_ge_fB2 :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A → fB2 q t ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t :=
  excess_ge_fB2_proof

/-- **(D2) Maximum of the closed form.** For `t ≥ q ≥ 2`, `f_q(t) ≤ (q − 1)/(2q² − q + 1)`. -/
theorem fB2_le_max :
  ∀ (q t : ℕ), 2 ≤ q → q ≤ t → fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) :=
  fB2_le_max_proof

/-- **(D2) The maximum is attained** at `t = 2q − 2` and at `t = 2q − 1`. -/
theorem fB2_at_max :
  ∀ (q : ℕ), 2 ≤ q →
    fB2 q (2 * q - 2) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) ∧
      fB2 q (2 * q - 1) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) :=
  fB2_at_max_proof

/-- **(D3) Lower bound (L1).** Let `q ≥ 2`, `r ≥ 2`, `t ≥ 2q − 2`. Every `CA(N; t, t + r, q)`
satisfies, in `ℤ`, `(2q² − q + 1) · (N − q^t) ≥ q^t · (q − 1)`. -/
theorem lower_bound :
  ∀ (q r t N : ℕ), 2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →
    ∀ A : Fin N → Fin (t + r) → Fin q, IsCoveringArray N t (t + r) q A →
      (q : ℤ) ^ t * ((q : ℤ) - 1) ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t) :=
  lower_bound_proof

/-- **(D4) The window `q ≤ t ≤ 2q − 2`.** For `q ≥ 3` and `q ≤ t ≤ 2q − 2` every
`CA(N; t, t + 2, q)` satisfies `(N − q^t)/q^t ≥ (t − q + 1)/(3q²)`. -/
theorem excess_ge_middle :
  ∀ (q t N : ℕ), 3 ≤ q → q ≤ t → t ≤ 2 * q - 2 → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      ((t : ℚ) - q + 1) / (3 * (q : ℚ) ^ 2) ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t :=
  excess_ge_middle_proof

/-- **(D5) Upper bound (L2).** Let `K` be a finite field with `|K| = s`, `q = s + 1`, `r ≥ 1`,
`n = t + r`, `D = t + 2r − 1`. There are `N` and a `CA(N; t, t + r, q)` with
`N · s^(D n) + q^n · ∏_{j<n} (s^D − s^j) ≤ q^n · s^(D n)`. -/
theorem upper_bound :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      N * s ^ ((t + 2 * r - 1) * (t + r))
          + q ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))
        ≤ q ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r)) :=
  upper_bound_proof

/-- **(D5) Upper bound, explicit (L3).** Same setting as `upper_bound`. There are `N` and a
`CA(N; t, t + r, q)` with, in `ℚ`, `N − q^t ≤ q^t · ((1 + 1/s)^r · s/(s − 1) − 1)`. -/
theorem upper_bound_explicit :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      (N : ℚ) - (q : ℚ) ^ t ≤
        (q : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1) :=
  upper_bound_explicit_proof

end DiagonalExcess
