/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import DiagonalExcess.Defs
public import DiagonalExcess.Cells

/-!
# Additional theorems (not part of the claim set of `comparator.json`)

Comparison cells from the exact form of Satz B2 (D1) with its monotonicity: the least excess `x₀`
with `q · lhsB2(x₀) ≥ dB2`, checked by the kernel (`decide +kernel`, `DiagonalExcess/Cells.lean`).
For small `q` the exact form is stronger than the closed forms (D2) and (D4); see the build plan,
§2.3. The cells are lower bounds only, not the true values of `CAN`.

Statements fixed in `tools/compare_statements.py`.
-/

@[expose] public section

namespace DiagonalExcess

/-- Exact form of B2 at `(t, q) = (4, 4)`: every `CA(N; 4, 6, 4)` has `N ≥ 256 + 22 = 278`. -/
theorem ca_4_6_4_ge_278 :
  ∀ (N : ℕ) (A : Fin N → Fin 6 → Fin 4), IsCoveringArray N 4 6 4 A → 278 ≤ N :=
  Cells.cell_4_4

/-- Exact form of B2 at `(t, q) = (5, 4)`: every `CA(N; 5, 7, 4)` has `N ≥ 1024 + 104 = 1128`. -/
theorem ca_5_7_4_ge_1128 :
  ∀ (N : ℕ) (A : Fin N → Fin 7 → Fin 4), IsCoveringArray N 5 7 4 A → 1128 ≤ N :=
  Cells.cell_5_4

/-- Exact form of B2 at `(t, q) = (5, 5)`: every `CA(N; 5, 7, 5)` has `N ≥ 3125 + 170 = 3295`. -/
theorem ca_5_7_5_ge_3295 :
  ∀ (N : ℕ) (A : Fin N → Fin 7 → Fin 5), IsCoveringArray N 5 7 5 A → 3295 ≤ N :=
  Cells.cell_5_5

/-- Exact form of B2 at `(t, q) = (6, 6)`: every `CA(N; 6, 8, 6)` has `N ≥ 46656 + 1845 = 48501`. -/
theorem ca_6_8_6_ge_48501 :
  ∀ (N : ℕ) (A : Fin N → Fin 8 → Fin 6), IsCoveringArray N 6 8 6 A → 48501 ≤ N :=
  Cells.cell_6_6

end DiagonalExcess
