/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Color
public import MdsQ9.Chain.Reps7

/-!
# The representatives of B7 are codes

`isCode_rep7`: each of the 11 lists `rep7 p` is a code of length 9 with 81 words and minimum
distance 8 (two words agree in at most one coordinate), so the hypothesis of
`no_code_t4_of_B7` names 11 codes of the right kind.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

theorem agr_comm (n a b : ℕ) : agr n a b = agr n b a := by
  rw [agr_eq, agr_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [eq_comm]

theorem dec_ne_of_agr {a b : ℕ} (h : agr 9 a b ≤ 1) : dec 9 a ≠ dec 9 b := by
  intro he
  have := hammingDist_dec_add_agr 9 a b
  rw [he, hammingDist_self] at this
  omega

theorem isCode_ofList9 (R : List ℕ) (hp : R.Pairwise fun a b => agr 9 a b ≤ 1) :
    IsCode (ofList 9 R) R.length 8 := by
  refine ⟨?_, ?_⟩
  · unfold ofList
    rw [List.toFinset_card_of_nodup, List.length_map]
    exact List.pairwise_map.mpr (hp.imp fun h => dec_ne_of_agr h)
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_ofList.mp hy
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    have h1 : agr 9 a b ≤ 1 := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hij : i ≠ j := fun h => hab (by subst h; rfl)
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact List.pairwise_iff_getElem.mp hp i j hi hj h
      · rw [agr_comm]; exact List.pairwise_iff_getElem.mp hp j i hj hi h
    have := hammingDist_dec_add_agr 9 a b
    omega

theorem pw00 : rep7W00.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw01 : rep7W01.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw02 : rep7W02.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw03 : rep7W03.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw04 : rep7W04.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw05 : rep7W05.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw06 : rep7W06.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw07 : rep7W07.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw08 : rep7W08.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw09 : rep7W09.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel
theorem pw10 : rep7W10.Pairwise fun a b => agr 9 a b ≤ 1 := by decide +kernel

/-- The 11 representatives are `(9, 81, 8)` codes. -/
theorem isCode_rep7 : ∀ p < 11, IsCode (rep7 p) 81 8 := by
  intro p hp
  interval_cases p
  · exact isCode_ofList9 _ pw00
  · exact isCode_ofList9 _ pw01
  · exact isCode_ofList9 _ pw02
  · exact isCode_ofList9 _ pw03
  · exact isCode_ofList9 _ pw04
  · exact isCode_ofList9 _ pw05
  · exact isCode_ofList9 _ pw06
  · exact isCode_ofList9 _ pw07
  · exact isCode_ofList9 _ pw08
  · exact isCode_ofList9 _ pw09
  · exact isCode_ofList9 _ pw10

end MdsQ9.Chain
