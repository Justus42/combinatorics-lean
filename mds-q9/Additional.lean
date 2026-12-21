/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import MdsQ9.Defs
public import MdsQ9.Reduction.Main

/-!
# Additional theorems: formalized in this project, but not part of the claim set

The theorems below are proved here and pass the same checks as the theorems of `Solution.lean`
(`Checks.lean` prints their axioms; CI admits only `propext`, `Classical.choice`, `Quot.sound`).
`comparator.json` and `Challenge.lean` do not name them. They are the single chain steps of the
building plan that the stage-1 theorem `mds_q9_of_length_eleven` combines:

* `no_code_t2` (T2): no `(11, 9², 10)` code, i.e. no 9 MOLS of order 9 (MOLS bound).
* `no_code_t3` (T3): no `(11, 9³, 9)` code (Bush's bound for `q = 9`), through Theorem D of
  `bush-excess` (`Can464.DSmall.satzDUnconditional`, copied unchanged).
* `no_code_t8` (T8): no `(11, 9⁸, 4)` code (parity argument after Bespalov).
* `no_code_large` (`t ≥ 9`): no `(k + 2, 9^k, 3)` code for `k ≥ 9` (sphere packing).
-/

@[expose] public section

namespace MdsQ9

/-- **T2**: there is no `(11, 9², 10)` code over `Fin 9`, i.e. no set of 9 mutually orthogonal
Latin squares of order 9. Source: `MdsQ9.no_code_t2` (`MdsQ9/Reduction/Small.lean`). -/
theorem no_code_eleven_t2 :
  ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 2) 10 :=
  no_code_t2

/-- **T3**: there is no `(11, 9³, 9)` code over `Fin 9` (Bush's bound for `q = 9`). Source:
`MdsQ9.no_code_t3` (`MdsQ9/Reduction/Main.lean`), through Theorem D of `bush-excess`. -/
theorem no_code_eleven_t3 :
  ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 3) 9 :=
  no_code_t3

/-- **T8**: there is no `(11, 9⁸, 4)` code over `Fin 9`. Source: `MdsQ9.no_code_t8`
(`MdsQ9/Reduction/Small.lean`). -/
theorem no_code_eleven_t8 :
  ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 8) 4 :=
  no_code_t8

/-- **`t ≥ 9`**: for `k ≥ 9` there is no `(k + 2, 9^k, 3)` code over `Fin 9`. Source:
`MdsQ9.no_code_large` (`MdsQ9/Reduction/Small.lean`). -/
theorem no_code_sphere :
  ∀ k : ℕ, 9 ≤ k → ∀ C : Finset (Fin (k + 2) → Fin 9), ¬ IsCode C (9 ^ k) 3 :=
  no_code_large

end MdsQ9
