/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Solution
public import Additional
public import LaguerreArcs.Corollary

/-!
# Checks (not part of a registry entry)

The axioms of the theorems of `comparator.json` (proved in `Solution.lean`), of the theorems of
`Additional.lean` and of the reductions of the corollaries to Satz K. CI fails if any list names
something other than `propext`, `Classical.choice`, `Quot.sound` (axiom gate,
`.github/workflows/lean.yml`).
-/

-- 1. Axioms of the theorems of comparator.json (Solution.lean).
#print axioms LaguerreArcs.no_arc
#print axioms LaguerreArcs.no_oa_four
#print axioms LaguerreArcs.oa_length_le
-- 2. Axioms of the theorems of Additional.lean.
#print axioms LaguerreArcs.sanity_three
#print axioms LaguerreArcs.sanity_oa_four_three
-- 3. Axioms of the reductions of the corollaries to Satz K (LaguerreArcs/Corollary.lean).
#print axioms LaguerreArcs.no_oa_four_of_no_arc
#print axioms LaguerreArcs.oa_length_le_of_no_arc
