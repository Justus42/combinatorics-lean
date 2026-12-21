/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import MdsQ9.Defs
public import MdsQ9.Reduction.Main

/-!
# Solution

Each theorem below has exactly the statement of the theorem of the same name in `Challenge.lean`,
built on the definitions of `MdsQ9/Defs.lean` (word for word those of `Challenge.lean`). The main
theorem `mds_q9` is not yet proved; it is listed in `tools/pending-theorems.json` and has no
counterpart here (stages 3–5 of the building plan).
-/

@[expose] public section

namespace MdsQ9

/-- **Stage 1**: E holds as soon as there is no `(11, 9^t, 12 − t)` code over `Fin 9` for
`t = 4, 5, 6, 7`. Source: `MdsQ9.mdsConjectureQ9_of_length_eleven`
(`MdsQ9/Reduction/Main.lean`). -/
theorem mds_q9_of_length_eleven :
  (∀ t : ℕ, 4 ≤ t → t ≤ 7 → ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ t) (12 - t)) →
    MdsConjectureQ9 :=
  mdsConjectureQ9_of_length_eleven

end MdsQ9
