/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import DiagonalExcess.Defs
public import Can464.Solution

/-!
# Comparison cells from the exact form of B2 (`Additional.lean`)

`Can464.Solution.x0_bound`: if `q · lhsB2(x₀ − 1) < D`, every `CA(N; t, t + 2, q)` has
`N ≥ q^t + x₀` (B2 and its monotonicity). The values `x₀ = 22, 104, 170, 1845` for
`(t, q) = (4, 4), (5, 4), (5, 5), (6, 6)` are checked by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace DiagonalExcess.Cells

theorem data_4_4 : (4 : ℤ) * Can464.lhsB2 4 4 (((22 : ℕ) : ℤ) - 1) < Can464.dB2 4 4 := by
  decide +kernel

theorem data_5_4 : (4 : ℤ) * Can464.lhsB2 5 4 (((104 : ℕ) : ℤ) - 1) < Can464.dB2 5 4 := by
  decide +kernel

theorem data_5_5 : (5 : ℤ) * Can464.lhsB2 5 5 (((170 : ℕ) : ℤ) - 1) < Can464.dB2 5 5 := by
  decide +kernel

theorem data_6_6 : (6 : ℤ) * Can464.lhsB2 6 6 (((1845 : ℕ) : ℤ) - 1) < Can464.dB2 6 6 := by
  decide +kernel

theorem cell_4_4 (N : ℕ) (A : Fin N → Fin 6 → Fin 4) (hA : IsCoveringArray N 4 6 4 A) :
    278 ≤ N := by
  have h := Can464.Solution.x0_bound 4 4 N (by norm_num) (by norm_num) A hA 22 (by norm_num)
    data_4_4
  norm_num at h
  exact h

theorem cell_5_4 (N : ℕ) (A : Fin N → Fin 7 → Fin 4) (hA : IsCoveringArray N 5 7 4 A) :
    1128 ≤ N := by
  have h := Can464.Solution.x0_bound 5 4 N (by norm_num) (by norm_num) A hA 104 (by norm_num)
    data_5_4
  norm_num at h
  exact h

theorem cell_5_5 (N : ℕ) (A : Fin N → Fin 7 → Fin 5) (hA : IsCoveringArray N 5 7 5 A) :
    3295 ≤ N := by
  have h := Can464.Solution.x0_bound 5 5 N (by norm_num) (by norm_num) A hA 170 (by norm_num)
    data_5_5
  norm_num at h
  exact h

theorem cell_6_6 (N : ℕ) (A : Fin N → Fin 8 → Fin 6) (hA : IsCoveringArray N 6 8 6 A) :
    48501 ≤ N := by
  have h := Can464.Solution.x0_bound 6 6 N (by norm_num) (by norm_num) A hA 1845 (by norm_num)
    data_6_6
  norm_num at h
  exact h

end DiagonalExcess.Cells
