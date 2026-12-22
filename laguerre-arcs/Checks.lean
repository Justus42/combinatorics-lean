/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Solution
public import Additional
public import LaguerreArcs.Corollary
public import LaguerreArcs.Rules
public import LaguerreArcs.ArcT

/-!
# Checks (not part of a registry entry)

The axioms of the proved theorems of `comparator.json` (`Solution.lean`), of the theorems of
`Additional.lean` and of the reductions of the corollaries to Satz K. CI fails if any list names
something other than `propext`, `Classical.choice`, `Quot.sound` (axiom gate,
`.github/workflows/lean.yml`). The theorems listed in `tools/pending-theorems.json` are not yet
proved and are not printed; until they are, part 3 prints the main intermediate results proved so
far.
-/

-- 1. Axioms of the theorems of Additional.lean.
#print axioms LaguerreArcs.sanity_three
#print axioms LaguerreArcs.sanity_oa_four_three
-- 2. Axioms of the reductions of the corollaries to Satz K (LaguerreArcs/Corollary.lean).
#print axioms LaguerreArcs.no_oa_four_of_no_arc
#print axioms LaguerreArcs.oa_length_le_of_no_arc
-- 3. Axioms of intermediate results of the proof of Satz K (LaguerreArcs/Basic.lean ... ArcT.lean).
#print axioms LaguerreArcs.card_pattern
#print axioms LaguerreArcs.rule3
#print axioms LaguerreArcs.rule4
#print axioms LaguerreArcs.F3
#print axioms LaguerreArcs.IsOvalAt.card_pencil_tangents
#print axioms LaguerreArcs.le_card_common_touch
#print axioms LaguerreArcs.card_triple_touch_le
#print axioms LaguerreArcs.card_touch_through_off_le
#print axioms LaguerreArcs.isOvalAt_arc
#print axioms LaguerreArcs.parity
