/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Solution
public import Additional

/-!
# Checks (not part of the Palomar entry)

1. The axioms of the six compared theorems (`Solution.lean`) and of the three theorems that are
   formalized in this repository, but not included in the registered claim set
   (`Additional.lean`). CI fails if any list names something other than `propext`,
   `Classical.choice`, `Quot.sound` (axiom gate, `.github/workflows/lean.yml`).
2. Bindings in the other direction: every statement of the source project `can-464` follows from
   the theorem of this project, by the same term.
   (`triples_parity_bound` has no source proposition there.)
3. Every definition of `BushExcess/Defs.lean` is the one of the source project (`Iff.rfl`/`rfl`),
   for each copy of it there.
-/

open BushExcess

-- 1a. Axioms of the compared theorems (comparator.json).
#print axioms BushExcess.parity_lemma
#print axioms BushExcess.coupling_bound
#print axioms BushExcess.theoremA_finite
#print axioms BushExcess.theoremA_limit
#print axioms BushExcess.corollaryB
#print axioms BushExcess.theoremD
-- 1b. Axioms of the theorems not included in the registered claim set (Additional.lean).
#print axioms BushExcess.triples_lemma
#print axioms BushExcess.triples_parity_bound
#print axioms BushExcess.theoremD_no_plane

-- 2. Bindings to the statements of the source project.
example : Can464.K3Coupling.ParityLemma.{0, 0} := BushExcess.parity_lemma.{0, 0}
example : Can464.K3Coupling.CouplingBound := BushExcess.coupling_bound
example : Can464.K4Rest.K4FinBound81 := BushExcess.theoremA_finite
example : Can464.K4Rest.K4LimitBound := BushExcess.theoremA_limit
example : Can464.K4Rest.K4Corollary := BushExcess.corollaryB
example : Can464.DSmall.TriplesLemma := BushExcess.triples_lemma
example : Can464.DSmall.SatzDUnconditional := BushExcess.theoremD
example : Can464.DSmall.SatzDNoPlaneUnconditional := BushExcess.theoremD_no_plane

-- 3. The definitions are those of the source project.
example (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    BushExcess.IsCoveringArray N t k q A ↔ Can464.K3Coupling.IsCoveringArray N t k q A := Iff.rfl
example (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    BushExcess.IsCoveringArray N t k q A ↔ Can464.K4Rest.IsCoveringArray N t k q A := Iff.rfl
example (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    BushExcess.IsCoveringArray N t k q A ↔ Can464.DSmall.IsCoveringArray N t k q A := Iff.rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) :
    BushExcess.agreeCount A J r = Can464.K3Coupling.agreeCount A J r := rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (i : Fin k) (a : Fin q) :
    BushExcess.colCount A i a = Can464.K3Coupling.colCount A i a := rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (i : Fin k) (a : Fin q) :
    BushExcess.colExcess A i a = Can464.K3Coupling.colExcess A i a := rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) :
    BushExcess.tripleExcess A J r = Can464.K3Coupling.tripleExcess A J r := rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (r : Fin N) :
    BushExcess.rowS A r = Can464.K3Coupling.rowS A r := rfl
example (N k q : ℕ) (A : Fin N → Fin k → Fin q) (r : Fin N) :
    BushExcess.rowH A r = Can464.K3Coupling.rowH A r := rfl
example (P ι : Type) [Fintype ι] [DecidableEq P] (B : ι → Finset P) (x : P) :
    BushExcess.blockDegree B x = Can464.K3Coupling.blockDegree B x := rfl
example (P ι : Type) [Fintype ι] [DecidableEq P] (B : ι → Finset P) (X : Finset P) :
    BushExcess.transversalTriples B X = Can464.K3Coupling.transversalTriples B X := rfl
example (P ι : Type) [Fintype ι] [DecidableEq P] (B : ι → Finset P) (X : Finset P) :
    BushExcess.transversalTriples B X = Can464.DSmall.transversalTriples B X := rfl
example (q : ℕ) (P ι : Type) [Fintype ι] [DecidableEq P] (B : ι → Finset P) (X : Finset P) :
    BushExcess.transversalExcess q B X = Can464.K3Coupling.transversalExcess q B X := rfl
example (q : ℕ) : BushExcess.tripleL q = Can464.DSmall.tripleL q := rfl
example (a b : ℕ) : BushExcess.ceilDiv a b = Can464.DSmall.ceilDiv a b := rfl
example (q : ℕ) : BushExcess.dBound q = Can464.DSmall.dBound q := rfl
example (q : ℕ) :
    BushExcess.HasProjectivePlaneOfOrder q ↔ Can464.DSmall.HasProjectivePlaneOfOrder q := Iff.rfl
