/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Solution
public import Additional
public import DiagonalExcess.Main
public import DiagonalExcess.Closed

/-!
# Checks (not part of a registry entry)

The axioms of the theorems of `comparator.json` (proved in `Solution.lean`), of the theorems of
`Additional.lean`, of the copied proofs used by `DiagonalExcess/Main.lean` and of the new proofs of
`DiagonalExcess/Closed.lean`. CI fails if any list names something other than `propext`,
`Classical.choice`, `Quot.sound` (axiom gate, `.github/workflows/lean.yml`).
-/

-- 1. Axioms of the theorems of comparator.json (Solution.lean).
#print axioms DiagonalExcess.b2_bound
#print axioms DiagonalExcess.lhsB2_strictMonoOn
#print axioms DiagonalExcess.excess_ge_fB2
#print axioms DiagonalExcess.fB2_le_max
#print axioms DiagonalExcess.fB2_at_max
#print axioms DiagonalExcess.lower_bound
#print axioms DiagonalExcess.excess_ge_middle
#print axioms DiagonalExcess.upper_bound
#print axioms DiagonalExcess.upper_bound_explicit
-- 2. Axioms of the theorems of Additional.lean.
#print axioms DiagonalExcess.ca_4_6_4_ge_278
#print axioms DiagonalExcess.ca_5_7_4_ge_1128
#print axioms DiagonalExcess.ca_5_7_5_ge_3295
#print axioms DiagonalExcess.ca_6_8_6_ge_48501
-- 3. Axioms of the copied proofs (Can464/).
#print axioms Can464.Solution.b2_bound
#print axioms Can464.Solution.lhsB2_strictMonoOn
#print axioms Can464.Solution.x0_bound
#print axioms Can464.R3Order.lowerBound
#print axioms Can464.R3Order.upperBound
#print axioms Can464.R3Order.upperBoundExplicit
-- 4. Axioms of the new proofs (DiagonalExcess/Closed.lean).
#print axioms DiagonalExcess.Closed.linear_b2
#print axioms DiagonalExcess.Closed.excess_ge_fB2
#print axioms DiagonalExcess.Closed.fB2_le_max
#print axioms DiagonalExcess.Closed.fB2_at_max
#print axioms DiagonalExcess.Closed.middle_le_fB2
