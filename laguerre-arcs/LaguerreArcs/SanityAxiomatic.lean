/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.Sanity
public import LaguerreArcs.ReedSolomon
public import LaguerreArcs.FromOA

/-!
# Sanity checks for the axiomatic definition (`LaguerrePlane`)

* `exists_laguerrePlane_three_arc`: the Laguerre plane of the parity-check layer of order 3
  (`Sanity.lean`) is a finite Laguerre plane of order 3 in the axiomatic sense with a 4-arc, so the
  hypotheses of `no_arc_laguerrePlane` are satisfiable (for `q = 3`, where `q ≤ 5` holds).
* `exists_laguerrePlane_seven`: the Reed–Solomon plane of order 7 (`ReedSolomon.lean`) is a finite
  Laguerre plane of order 7 in the axiomatic sense.
-/

@[expose] public section

namespace LaguerreArcs

/-- A finite Laguerre plane of order 3 (axioms (L1)–(L4)) with a 4-arc. -/
theorem exists_laguerrePlane_three_arc :
    ∃ L : LaguerrePlane (Fin 4 × Fin 3), L.IsFiniteOfOrder 3 ∧ ∃ A, L.IsArc 4 A :=
  ⟨_, LaguerrePlane.isFiniteOfOrder_ofIsOA sumZero_three_isOA_isArc.1 (by norm_num),
    _, LaguerrePlane.isArc_ofIsOA sumZero_three_isOA_isArc.1 (by norm_num)
      sumZero_three_isOA_isArc.2⟩

/-- A finite Laguerre plane of order 7 (axioms (L1)–(L4)). -/
theorem exists_laguerrePlane_seven :
    ∃ L : LaguerrePlane (Fin 8 × Fin 7), L.IsFiniteOfOrder 7 :=
  ⟨_, LaguerrePlane.isFiniteOfOrder_ofIsOA rs_three_isOA (by norm_num)⟩

end LaguerreArcs
