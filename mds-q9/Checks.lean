/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Solution
public import Additional

/-!
# Checks (not part of a registry entry)

1. The axioms of the proved theorems of `comparator.json` (`Solution.lean`) and of the theorems of
   `Additional.lean`. CI fails if any list names something other than `propext`,
   `Classical.choice`, `Quot.sound` (axiom gate, `.github/workflows/lean.yml`). The theorems
   listed in `tools/pending-theorems.json` are not yet proved and are not printed.
2. The copied Theorem D is the statement of `bush-excess` (`Can464.DSmall.SatzDUnconditional`).
-/

-- 1a. Axioms of the proved theorems of comparator.json (Solution.lean).
#print axioms MdsQ9.mds_q9_of_length_eleven
-- 1b. Axioms of the theorems of Additional.lean.
#print axioms MdsQ9.no_code_eleven_t2
#print axioms MdsQ9.no_code_eleven_t3
#print axioms MdsQ9.no_code_eleven_t8
#print axioms MdsQ9.no_code_sphere
#print axioms MdsQ9.radius_n10k6
#print axioms MdsQ9.radius_n10k5_01
#print axioms MdsQ9.radius_n10k5_02
#print axioms MdsQ9.radius_n10k4
#print axioms MdsQ9.radius_n10k3
#print axioms MdsQ9.isCode_rep7
#print axioms MdsQ9.radius_t3_of_B7
#print axioms MdsQ9.no_code_eleven_t4_of_B7
#print axioms MdsQ9.isCode_rep6
#print axioms MdsQ9.equiv_t3_of_B6
#print axioms MdsQ9.radius_t4_of_B6
#print axioms MdsQ9.no_code_eleven_t5_of_B6
#print axioms MdsQ9.isCode_rep5
#print axioms MdsQ9.equiv_t3_6_of_B5
#print axioms MdsQ9.equiv_t4_6_of_B5
#print axioms MdsQ9.radius_t5_6_of_B5
#print axioms MdsQ9.no_code_eleven_t6_of_B5
#print axioms MdsQ9.isCode_rep3_5
#print axioms MdsQ9.equiv_t4_5_of_H7
#print axioms MdsQ9.equiv_t5_5_of_H7
#print axioms MdsQ9.radius_t6_5_of_H7
#print axioms MdsQ9.no_code_eleven_t7_of_H7

-- 2. The copied theorem is the unconditional Theorem D of bush-excess.
example : Can464.DSmall.SatzDUnconditional := Can464.DSmall.satzDUnconditional
