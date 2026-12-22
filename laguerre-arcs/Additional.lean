/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.Sanity

/-!
# Additional theorems (not part of the claim set of `comparator.json`)

Sanity check for `q = 3`: the hypotheses of `no_arc` are satisfiable there, and `no_oa_four` does
not hold for `q = 3`. The parity-check code `Σ wᵢ = 0` over `Fin 3`

* of length 4 is a Laguerre plane of order 3 with the 4-arc `(1, 0, 0, 0)` (`sanity_three`), so
  Satz K gives only `3 ≤ 5` there;
* of length 5 is an orthogonal array of strength 4 and index 1 with `q + 2 = 5` columns
  (`sanity_oa_four_three`).

Statements fixed in `tools/compare_statements.py`.
-/

@[expose] public section

namespace LaguerreArcs

/-- For `q = 3` the layer `Σ wᵢ = 0` of length 4 is a Laguerre plane of order 3, and
`(1, 0, 0, 0)` is a 4-arc of it. -/
theorem sanity_three :
  IsOA 3 (Finset.univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0) ∧
    IsArc (Finset.univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0) ![1, 0, 0, 0] :=
  sumZero_three_isOA_isArc

/-- For `q = 3` the code `Σ wᵢ = 0` of length `q + 2 = 5` is an orthogonal array of strength 4 and
index 1. -/
theorem sanity_oa_four_three :
  IsOA 4 (Finset.univ.filter fun w : Fin 5 → Fin 3 => ∑ j, w j = 0) :=
  sumZero_five_isOA

end LaguerreArcs
