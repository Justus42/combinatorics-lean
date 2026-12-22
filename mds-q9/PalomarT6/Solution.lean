/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Solution
public import MdsQ9.Chain.Reps7Ok
public import MdsQ9.Chain.T4
public import MdsQ9.Chain.Reps6Ok
public import MdsQ9.Chain.T5
public import MdsQ9.Chain.Reps5Ok
public import MdsQ9.Chain.T6

/-!
# mds-q9, preflight entry `t ≤ 6`: solution module

Solution module of the comparator configuration `palomar-t6/comparator.json`. It adds no
declaration of its own: it imports the modules that prove the seven theorems of
`PalomarT6/Challenge.lean` (`Solution.lean`, `MdsQ9/Chain/Reps7Ok.lean`, `T4.lean`,
`Reps6Ok.lean`, `T5.lean`, `Reps5Ok.lean`, `T6.lean`), unchanged. Not a registry entry.
-/
