/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.SatzK

/-!
# Solution

Each theorem below has exactly the statement of the theorem of the same name in `Challenge.lean`,
built on the definitions of `LaguerreArcs/Defs.lean` (word for word those of `Challenge.lean`).
The proofs are in `LaguerreArcs/SatzK.lean` (Satz K) and `LaguerreArcs/Corollary.lean` (the
reductions of the corollaries to Satz K).
-/

@[expose] public section

namespace LaguerreArcs

/-- **Satz K.** A Laguerre plane of odd order `q` (an orthogonal array of strength 3 and index 1 on
`q + 1` columns over `q` symbols) with a `(q + 1)`-arc has `q ≤ 5`. -/
theorem no_arc :
  ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
    ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5 :=
  satz_k

/-- For odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1 with `q + 2` columns
over `q` symbols. -/
theorem no_oa_four :
  ∀ (q : ℕ), Odd q → 7 ≤ q → ∀ C : Finset (Fin (q + 2) → Fin q), ¬ IsOA 4 C :=
  no_oa_four_proof

/-- For odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1 over `q` symbols has at
most `q + t - 3` columns. -/
theorem oa_length_le :
  ∀ (q t n : ℕ), Odd q → 7 ≤ q → 4 ≤ t → ∀ C : Finset (Fin n → Fin q), IsOA t C →
    n ≤ q + t - 3 :=
  oa_length_le_proof

end LaguerreArcs
