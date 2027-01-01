/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import DiagonalExcess.Defs
public import DiagonalExcess.Closed
public import Can464.Solution
public import Can464.R3OrderChain

/-!
# Proofs of the statements of `Challenge.lean`

Each `*_proof` has the statement of the theorem of `Challenge.lean` without `_proof`
(`Solution.lean` binds them). The definitions of `DiagonalExcess.Defs` have the same text as those
of the copied `Can464/Challenge.lean` (`IsCoveringArray`, `lhsB2`, `dB2`) and
`Can464/R3OrderChallenge.lean` (`IsCoveringArray`); the bindings below are checked by `Iff.rfl` and
`rfl`, so the copied proofs apply unchanged.

* (D1) `b2_bound_proof`, `lhsB2_strictMonoOn_proof`: `Can464.Solution.b2_bound`,
  `Can464.Solution.lhsB2_strictMonoOn` (copied `B2Chain.lean`).
* (D2) `excess_ge_fB2_proof`, `fB2_le_max_proof`, `fB2_at_max_proof`: new,
  `DiagonalExcess/Closed.lean`.
* (D3) `lower_bound_proof`: `Can464.R3Order.lowerBound` (copied `R3OrderChain.lean`).
* (D4) `excess_ge_middle_proof`: new, (D2) and `Closed.middle_le_fB2`.
* (D5) `upper_bound_proof`, `upper_bound_explicit_proof`: `Can464.R3Order.upperBound`,
  `Can464.R3Order.upperBoundExplicit` (copied `R3OrderChain.lean`, `RangBruecke.lean`,
  `RangAllgemein.lean`).
-/

@[expose] public section

namespace DiagonalExcess

universe u

/-- The covering-array predicate is that of the copied B2 source. -/
theorem isCoveringArray_iff_can464 (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    IsCoveringArray N t k q A ↔ Can464.IsCoveringArray N t k q A :=
  Iff.rfl

/-- The covering-array predicate is that of the copied (L1)–(L3) source. -/
theorem isCoveringArray_iff_r3Order (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    IsCoveringArray N t k q A ↔ Can464.R3Order.IsCoveringArray N t k q A :=
  Iff.rfl

theorem lhsB2_eq_can464 : lhsB2 = Can464.lhsB2 := rfl

theorem dB2_eq_can464 : dB2 = Can464.dB2 := rfl

theorem b2_bound_proof :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) :=
  fun t q N hq hqt A hA => Can464.Solution.b2_bound t q N hq hqt A hA

theorem lhsB2_strictMonoOn_proof :
  ∀ (t q : ℕ), 2 ≤ q → q ≤ t → StrictMonoOn (lhsB2 t q) (Set.Ici 0) :=
  fun t q hq hqt => Can464.Solution.lhsB2_strictMonoOn t q hq hqt

theorem excess_ge_fB2_proof :
  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A → fB2 q t ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t :=
  fun t q N hq hqt A hA => Closed.excess_ge_fB2 t q N hq hqt A hA

theorem fB2_le_max_proof :
  ∀ (q t : ℕ), 2 ≤ q → q ≤ t → fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) :=
  Closed.fB2_le_max

theorem fB2_at_max_proof :
  ∀ (q : ℕ), 2 ≤ q →
    fB2 q (2 * q - 2) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) ∧
      fB2 q (2 * q - 1) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) :=
  Closed.fB2_at_max

theorem lower_bound_proof :
  ∀ (q r t N : ℕ), 2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →
    ∀ A : Fin N → Fin (t + r) → Fin q, IsCoveringArray N t (t + r) q A →
      (q : ℤ) ^ t * ((q : ℤ) - 1) ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t) :=
  Can464.R3Order.lowerBound

theorem excess_ge_middle_proof :
  ∀ (q t N : ℕ), 3 ≤ q → q ≤ t → t ≤ 2 * q - 2 → ∀ A : Fin N → Fin (t + 2) → Fin q,
    IsCoveringArray N t (t + 2) q A →
      ((t : ℚ) - q + 1) / (3 * (q : ℚ) ^ 2) ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t :=
  fun q t N hq hqt ht A hA =>
    le_trans (Closed.middle_le_fB2 q t (by omega) hqt ht)
      (Closed.excess_ge_fB2 t q N (by omega) hqt A hA)

theorem upper_bound_proof :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      N * s ^ ((t + 2 * r - 1) * (t + r))
          + q ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))
        ≤ q ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r)) :=
  Can464.R3Order.upperBound.{u}

theorem upper_bound_explicit_proof :
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      (N : ℚ) - (q : ℚ) ^ t ≤
        (q : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1) :=
  Can464.R3Order.upperBoundExplicit.{u}

end DiagonalExcess
