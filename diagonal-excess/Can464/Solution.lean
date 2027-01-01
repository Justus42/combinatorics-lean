/-
Round 12 of the target `can-464`: the statements of `Challenge.lean` derived from the chain B2
(`B2Chain.lean`, Glieder 1 to 11).

`Challenge.lean` cannot import `B2Chain.lean` (B2Chain imports Challenge), so the statements are
repeated here word for word, in the namespace `Can464.Solution`. The `example`s marked
"same statement" check with `rfl` that each repeated statement is the statement of
`Challenge.lean`. The `sorry`s in `Challenge.lean` stay; the proofs are the theorems below.

* `b2_bound` (Satz B2, inequality (1)): from `Can464.B2.b2_bound_of_glieder`.
* `lhsB2_strictMonoOn` (Satz B2, monotonicity): from Glied 2 (`glied2_lhs`, step `≥ t ≥ 1`).
* `x0_bound`: if `q * A(x₀ - 1) < D` with `x₀ ≥ 1`, then every `CA(N; t, t + 2, q)` has
  `N ≥ q ^ t + x₀` (Glied 12 to 14, "Glied 2 rules out all smaller x").
* Glied 12 and 13: `278` and `3295`; then `264` and `3150` as corollaries.
* Glied 14: the five comparison cells; only the bounds from B2 are stated, not the true values.

All numerical values are computed by the kernel (`decide +kernel`), without native code.

Copy in `Justus42/combinatorics-lean`, project `diagonal-excess`: the `example`s "same statement"
are removed, because the copied `Can464/Challenge.lean` keeps only the definitions. Nothing else
is changed.
The statements and axioms are printed by the build workflow (round 13), not by this file.
-/
module

public import Can464.B2Chain

@[expose] public section

namespace Can464.Solution

open Can464

/-- **Satz B2, inequality (1)** (statement of `Can464.b2_bound`). -/
theorem b2_bound (t q N : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t)
    (A : Fin N → Fin (t + 2) → Fin q) (hA : IsCoveringArray N t (t + 2) q A) :
    q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) :=
  B2.b2_bound_of_glieder t q N hq hqt A hA

/-- Glied 2 iterated: `A(a) < A(a + k + 1)` for `a ≥ 0`. -/
theorem lhsB2_lt_add (t q : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) (a : ℤ) (ha : 0 ≤ a) :
    ∀ k : ℕ, lhsB2 t q a < lhsB2 t q (a + k + 1) := by
  intro k
  induction k with
  | zero =>
    have h := B2.glied2_lhs t q hq hqt a ha
    have : (1 : ℤ) ≤ t := by omega
    simp only [Nat.cast_zero, add_zero]
    omega
  | succ k ih =>
    have h := B2.glied2_lhs t q hq hqt (a + k + 1) (by omega)
    have : (1 : ℤ) ≤ t := by omega
    have e : a + ((k + 1 : ℕ) : ℤ) + 1 = a + k + 1 + 1 := by push_cast; ring
    rw [e]
    omega

/-- **Satz B2, monotonicity** (statement of `Can464.lhsB2_strictMonoOn`). -/
theorem lhsB2_strictMonoOn (t q : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) :
    StrictMonoOn (lhsB2 t q) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℤ) ≤ a := ha
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + k + 1 := ⟨(b - a - 1).toNat, by omega⟩
  rw [hk]
  exact lhsB2_lt_add t q hq hqt a ha' k

/-- The step of Glied 12 to 14: if `x₀ ≥ 1` and `q * A(x₀ - 1) < D`, then every
`CA(N; t, t + 2, q)` with `t ≥ q ≥ 2` has `q ^ t + x₀ ≤ N`. -/
theorem x0_bound (t q N : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t)
    (A : Fin N → Fin (t + 2) → Fin q) (hA : IsCoveringArray N t (t + 2) q A)
    (x₀ : ℕ) (hx₀ : 1 ≤ x₀) (hlt : (q : ℤ) * lhsB2 t q ((x₀ : ℤ) - 1) < dB2 t q) :
    q ^ t + x₀ ≤ N := by
  obtain ⟨hN, hD⟩ := b2_bound t q N hq hqt A hA
  by_contra hcon
  push Not at hcon
  have hx : (N : ℤ) - (q : ℤ) ^ t ≤ (x₀ : ℤ) - 1 := by
    have : (N : ℤ) < ((q ^ t + x₀ : ℕ) : ℤ) := by exact_mod_cast hcon
    push_cast at this
    omega
  have h0 : (0 : ℤ) ≤ (N : ℤ) - (q : ℤ) ^ t := by
    have : ((q ^ t : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    push_cast at this
    omega
  have hmono : lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) ≤ lhsB2 t q ((x₀ : ℤ) - 1) :=
    (lhsB2_strictMonoOn t q hq hqt).monotoneOn h0 (by simp only [Set.mem_Ici]; omega) hx
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have := mul_le_mul_of_nonneg_left hmono hq0
  omega

/-! ### Glied 12 and 13 -/

/-- Glied 12 data: `4 * A(21) = 4 * 189 = 756 < 768 = D`. -/
theorem glied12_data : (4 : ℤ) * lhsB2 4 4 (((22 : ℕ) : ℤ) - 1) < dB2 4 4 := by decide +kernel

/-- Glied 13 data: `5 * A(169) = 5 * 2483 = 12415 < 12500 = D`. -/
theorem glied13_data : (5 : ℤ) * lhsB2 5 5 (((170 : ℕ) : ℤ) - 1) < dB2 5 5 := by decide +kernel

/-- B2, Glied 12: every `CA(N; 4, 6, 4)` has at least 278 rows. -/
theorem ca_4_6_4_ge_278 (N : ℕ) (A : Fin N → Fin 6 → Fin 4)
    (hA : IsCoveringArray N 4 6 4 A) : 278 ≤ N := by
  have h := x0_bound 4 4 N (by norm_num) (by norm_num) A hA 22 (by norm_num)
    (by exact_mod_cast glied12_data)
  norm_num at h
  exact h

/-- B2, Glied 13: every `CA(N; 5, 7, 5)` has at least 3295 rows. -/
theorem ca_5_7_5_ge_3295 (N : ℕ) (A : Fin N → Fin 7 → Fin 5)
    (hA : IsCoveringArray N 5 7 5 A) : 3295 ≤ N := by
  have h := x0_bound 5 5 N (by norm_num) (by norm_num) A hA 170 (by norm_num)
    (by exact_mod_cast glied13_data)
  norm_num at h
  exact h

/-- B1, Folgerung 2 (old statement), from Glied 12. -/
theorem ca_4_6_4_ge_264 (N : ℕ) (A : Fin N → Fin 6 → Fin 4)
    (hA : IsCoveringArray N 4 6 4 A) : 264 ≤ N :=
  le_trans (by norm_num) (ca_4_6_4_ge_278 N A hA)

/-- B1, Folgerung 3 (old statement), from Glied 13. -/
theorem ca_5_7_5_ge_3150 (N : ℕ) (A : Fin N → Fin 7 → Fin 5)
    (hA : IsCoveringArray N 5 7 5 A) : 3150 ≤ N :=
  le_trans (by norm_num) (ca_5_7_5_ge_3295 N A hA)

/-! ### Glied 14: the comparison cells (only the bounds from B2) -/

/-- Glied 14, `(2, 4, 2)`: `x₀ = 1`, bound `5`. -/
theorem glied14_2_4_2 (N : ℕ) (A : Fin N → Fin 4 → Fin 2)
    (hA : IsCoveringArray N 2 4 2 A) : 5 ≤ N := by
  have h := x0_bound 2 2 N (by norm_num) (by norm_num) A hA 1 (by norm_num)
    (by decide +kernel)
  norm_num at h
  exact h

/-- Glied 14, `(3, 5, 2)`: `x₀ = 2`, bound `10`. -/
theorem glied14_3_5_2 (N : ℕ) (A : Fin N → Fin 5 → Fin 2)
    (hA : IsCoveringArray N 3 5 2 A) : 10 ≤ N := by
  have h := x0_bound 3 2 N (by norm_num) (by norm_num) A hA 2 (by norm_num)
    (by decide +kernel)
  norm_num at h
  exact h

/-- Glied 14, `(4, 6, 2)`: `x₀ = 3`, bound `19`. -/
theorem glied14_4_6_2 (N : ℕ) (A : Fin N → Fin 6 → Fin 2)
    (hA : IsCoveringArray N 4 6 2 A) : 19 ≤ N := by
  have h := x0_bound 4 2 N (by norm_num) (by norm_num) A hA 3 (by norm_num)
    (by decide +kernel)
  norm_num at h
  exact h

/-- Glied 14, `(5, 7, 2)`: `x₀ = 4`, bound `36`. -/
theorem glied14_5_7_2 (N : ℕ) (A : Fin N → Fin 7 → Fin 2)
    (hA : IsCoveringArray N 5 7 2 A) : 36 ≤ N := by
  have h := x0_bound 5 2 N (by norm_num) (by norm_num) A hA 4 (by norm_num)
    (by decide +kernel)
  norm_num at h
  exact h

/-- Glied 14, `(3, 5, 3)`: `x₀ = 5`, bound `32`. -/
theorem glied14_3_5_3 (N : ℕ) (A : Fin N → Fin 5 → Fin 3)
    (hA : IsCoveringArray N 3 5 3 A) : 32 ≤ N := by
  have h := x0_bound 3 3 N (by norm_num) (by norm_num) A hA 5 (by norm_num)
    (by decide +kernel)
  norm_num at h
  exact h

end Can464.Solution
