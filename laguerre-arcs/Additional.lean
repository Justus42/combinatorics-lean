/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.Sanity
public import LaguerreArcs.ReedSolomon
public import LaguerreArcs.SanityAxiomatic

/-!
# Additional theorems (not part of the claim set of `comparator.json`)

**Sanity check for `q = 3`**: the hypotheses of `no_arc` are satisfiable there, and `no_oa_four`
does not hold for `q = 3`. The parity-check code `Σ wᵢ = 0` over `Fin 3`

* of length 4 is a Laguerre plane of order 3 with the 4-arc `(1, 0, 0, 0)` (`sanity_three`), so
  Satz K gives only `3 ≤ 5` there;
* of length 5 is an orthogonal array of strength 4 and index 1 with `q + 2 = 5` columns
  (`sanity_oa_four_three`).

**Plausibility check for `q = 7`**: the doubly extended Reed–Solomon codes over `ZMod 7` (values of
the polynomials of degree `< k` at `0, …, 6`, and the coefficient of `X ^ (k - 1)` at the eighth
column; the alphabet `Fin 7` is identified with `ZMod 7` by `ZMod.finEquiv 7`)

* for `k = 3` form a Laguerre plane of order 7 in orthogonal-array form (`sanity_seven_laguerre`);
* for `k = 4` form an orthogonal array of strength 4 and index 1 with `q + 1 = 8` columns
  (`sanity_seven_oa_four`), so the bound `q + 1` of `no_oa_four` (no `q + 2` columns) is attained.

Proof by interpolation (`LaguerreArcs/ReedSolomon.lean`): two distinct polynomials of degree `< k`
agree in fewer than `k` columns.

**The axiomatic definition is not vacuous** (`LaguerreArcs/FromOA.lean`, the converse direction of
the translation used for `no_arc_laguerrePlane`: the graphs of the words of an orthogonal array of
strength 3 and index 1 on `q + 1` columns, `q ≥ 2`, are the circles of a Laguerre plane of order
`q` in the sense of `LaguerrePlane`):

* `sanity_three_laguerrePlane`: a finite Laguerre plane of order 3 with a 4-arc exists, so the
  hypotheses of `no_arc_laguerrePlane` are satisfiable for `q = 3`;
* `sanity_seven_laguerrePlane`: a finite Laguerre plane of order 7 exists.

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

/-- For `q = 7`, the doubly extended Reed–Solomon code of dimension 3 over `ZMod 7` (polynomials of
degree at most 2 evaluated at `0, …, 6`, the coefficient of `X ^ 2` at column 7) is a Laguerre plane
of order 7: an orthogonal array of strength 3 and index 1 on `q + 1 = 8` columns. -/
theorem sanity_seven_laguerre :
  IsOA 3 ((Finset.univ : Finset (Fin 3 → ZMod 7)).image fun c (j : Fin 8) =>
    (ZMod.finEquiv 7).symm
      (if j = 7 then c 2 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2)) :=
  rs_three_isOA

/-- For `q = 7`, the doubly extended Reed–Solomon code of dimension 4 over `ZMod 7` is an orthogonal
array of strength 4 and index 1 with `q + 1 = 8` columns. -/
theorem sanity_seven_oa_four :
  IsOA 4 ((Finset.univ : Finset (Fin 4 → ZMod 7)).image fun c (j : Fin 8) =>
    (ZMod.finEquiv 7).symm
      (if j = 7 then c 3 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2 +
        c 3 * ((j : ℕ) : ZMod 7) ^ 3)) :=
  rs_four_isOA

/-- There is a finite Laguerre plane of order 3 in the axiomatic sense with a 4-arc. -/
theorem sanity_three_laguerrePlane :
  ∃ L : LaguerrePlane (Fin 4 × Fin 3), L.IsFiniteOfOrder 3 ∧ ∃ A, L.IsArc 4 A :=
  exists_laguerrePlane_three_arc

/-- There is a finite Laguerre plane of order 7 in the axiomatic sense. -/
theorem sanity_seven_laguerrePlane :
  ∃ L : LaguerrePlane (Fin 8 × Fin 7), L.IsFiniteOfOrder 7 :=
  exists_laguerrePlane_seven

end LaguerreArcs
