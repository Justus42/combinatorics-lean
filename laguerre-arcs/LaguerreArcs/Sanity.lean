/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs

/-!
# Sanity check: the parity-check code `Σ wᵢ = 0`

The words `w : Fin (m + 1) → Fin q` with `Σ wᵢ = 0` form an orthogonal array of strength `m` and
index 1 (`isOA_sumZero`). For `q = 3`: length 5 gives an orthogonal array of strength 4 with
`q + 2` columns, length 4 a Laguerre plane of order 3, and the word `(1, 0, 0, 0)` (sum `1 ≠ 0`)
is a 4-arc of it (`isArc_sumZero_three`). So the hypotheses of Satz K are satisfiable for `q = 3`,
where its conclusion `q ≤ 5` holds.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

/-- The parity-check code of length `m + 1` over `Fin q` is an orthogonal array of strength `m` and
index 1: the coordinates outside a set of `m` coordinates are a single coordinate `k`, and
`w k` is fixed by the other coordinates. -/
theorem isOA_sumZero (m q : ℕ) [NeZero q] :
    IsOA m (univ.filter fun w : Fin (m + 1) → Fin q => ∑ j, w j = 0) := by
  intro S hS a
  -- the missing coordinate
  have hlt : S.card < (univ : Finset (Fin (m + 1))).card := by simp [hS]
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hSk : S = univ.erase k := by
    apply eq_of_subset_of_card_le
    · intro j hj
      exact mem_erase.2 ⟨fun h => hk (h ▸ hj), mem_univ _⟩
    · simp [hS]
  set w := Function.update a k (-(∑ j ∈ univ.erase k, a j)) with hw
  have hwj : ∀ j ∈ univ.erase k, w j = a j := fun j hj =>
    Function.update_of_ne (ne_of_mem_erase hj) _ _
  have hsum : ∀ v : Fin (m + 1) → Fin q, ∑ j, v j = v k + ∑ j ∈ univ.erase k, v j :=
    fun v => (add_sum_erase _ _ (mem_univ k)).symm
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · simp only [mem_filter, mem_univ, true_and]
    rw [hsum, sum_congr rfl hwj, hw, Function.update_self]
    exact neg_add_cancel _
  · intro j hj
    exact hwj j (hSk ▸ hj)
  · rintro v ⟨hv, hva⟩
    have hv0 : ∑ j, v j = 0 := (mem_filter.1 hv).2
    have hva' : ∀ j ∈ univ.erase k, v j = a j := fun j hj => hva j (hSk ▸ hj)
    funext j
    by_cases hj : j = k
    · subst hj
      rw [hsum, sum_congr rfl hva'] at hv0
      rw [hw, Function.update_self]
      exact eq_neg_of_add_eq_zero_left hv0
    · rw [hva' j (mem_erase.2 ⟨hj, mem_univ _⟩), hwj j (mem_erase.2 ⟨hj, mem_univ _⟩)]

/-- For `q = 3` the word `(1, 0, 0, 0)` is a 4-arc of the Laguerre plane `Σ wᵢ = 0` of order 3:
a word that agrees with it in all four coordinates would be it, but its sum is `1 ≠ 0`. -/
theorem isArc_sumZero_three :
    IsArc (univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0) ![1, 0, 0, 0] := by
  intro w hw
  have hw0 : ∑ j, w j = 0 := (mem_filter.1 hw).2
  by_contra h
  have hfull : (univ.filter fun j => w j = (![1, 0, 0, 0] : Fin 4 → Fin 3) j) = univ := by
    apply eq_univ_of_card
    have := card_le_univ (univ.filter fun j => w j = (![1, 0, 0, 0] : Fin 4 → Fin 3) j)
    simp only [Fintype.card_fin] at this ⊢
    omega
  have hwK : w = ![1, 0, 0, 0] := by
    funext j
    have : j ∈ univ.filter fun j => w j = (![1, 0, 0, 0] : Fin 4 → Fin 3) j := by
      rw [hfull]; exact mem_univ j
    exact (mem_filter.1 this).2
  rw [hwK] at hw0
  revert hw0
  decide

/-- The statement `sanity_three` of `Additional.lean`. -/
theorem sumZero_three_isOA_isArc :
    IsOA 3 (Finset.univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0) ∧
      IsArc (Finset.univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0) ![1, 0, 0, 0] :=
  ⟨isOA_sumZero 3 3, isArc_sumZero_three⟩

/-- The statement `sanity_oa_four_three` of `Additional.lean`. -/
theorem sumZero_five_isOA :
    IsOA 4 (Finset.univ.filter fun w : Fin 5 → Fin 3 => ∑ j, w j = 0) :=
  isOA_sumZero 4 3

end LaguerreArcs
