/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Basic

/-!
# Touching circles (F1)

Two circles `u`, `v` touch (`Touch u v`) if they have exactly one common point. A circle `v` touches
`u` at the point `(j, u j)` iff `agr u v = {j}`.

* `card_touch_at_through` (core of F1): through a point `(l, b)` not on `u` and not parallel to
  `(j, u j)` passes exactly one circle that touches `u` at `(j, u j)`.
* `card_touch_at`: exactly `q − 1` circles touch `u` at a given point (Dot 1.1, 1.2).
* `card_touch_through_mem`, `card_touch_through`: through a point `(l, b)` not on `u` pass exactly
  `|M|` circles touching `u` at a point of a column of `M` (`l ∉ M`), so `q` touching circles in
  all.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ}

/-- Two words touch: they agree in exactly one column. -/
abbrev Touch {n : ℕ} (u v : Fin n → Fin q) : Prop := (agr u v).card = 1

theorem touch_comm {n : ℕ} {u v : Fin n → Fin q} : Touch u v ↔ Touch v u := by
  rw [Touch, Touch, agr_comm]

theorem touch_iff {n : ℕ} {u v : Fin n → Fin q} : Touch u v ↔ ∃ m, agr u v = {m} :=
  card_eq_one

theorem agr_eq_singleton_iff {n : ℕ} {u v : Fin n → Fin q} {j : Fin n} :
    agr u v = {j} ↔ u j = v j ∧ ∀ m, u m = v m → m = j := by
  constructor
  · intro h
    refine ⟨mem_agr.1 (h ▸ mem_singleton_self j), fun m hm => ?_⟩
    have : m ∈ agr u v := mem_agr.2 hm
    rw [h] at this
    exact mem_singleton.1 this
  · rintro ⟨h1, h2⟩
    ext m
    simp only [mem_agr, mem_singleton]
    exact ⟨h2 m, fun h => h ▸ h1⟩

/-- A sum over the columns of a function that is `1` except in one column, where it is `0`. -/
theorem sum_ite_erase {n : ℕ} (s : Finset (Fin n)) {l : Fin n} (hl : l ∈ s) (f : Fin n → ℕ)
    (hf : ∀ m ∈ s, f m = if m = l then 0 else 1) : ∑ m ∈ s, f m = s.card - 1 := by
  rw [← add_sum_erase s f hl, hf l hl]
  have : ∑ m ∈ s.erase l, f m = ∑ m ∈ s.erase l, 1 :=
    sum_congr rfl fun m hm => by rw [hf m (mem_of_mem_erase hm)]; simp [ne_of_mem_erase hm]
  rw [this, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hl]
  simp

variable {L : Finset (Fin (q + 1) → Fin q)}

/-- **F1, core.** Let `u` be a circle, `j ≠ l` two generators and `b ≠ u l`. Exactly one circle
passes through `(l, b)` and touches `u` at `(j, u j)`. -/
theorem card_touch_at_through (hL : IsOA 3 L) (hq : 2 ≤ q) {u : Fin (q + 1) → Fin q} (hu : u ∈ L)
    {j l : Fin (q + 1)} (hjl : j ≠ l) {b : Fin q} (hb : b ≠ u l) :
    (L.filter fun v => v l = b ∧ agr u v = {j}).card = 1 := by
  set F := L.filter fun v => v j = u j ∧ v l = b with hFdef
  have hF : F.card = q := card_filter_two hL hq hjl (u j) b
  have hfan := card_fan u {j} F (by
    intro v hv
    obtain ⟨hvL, -, hvb⟩ := by simpa [hFdef] using hv
    have hne : u ≠ v := fun h => hb (h ▸ hvb.symm)
    have h2 := card_agr_le_two hL hu hvL hne
    have hj : j ∈ agr u v := by simp [mem_agr, (mem_filter.1 hv).2.1]
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hj)]
    simp only [card_singleton]
    omega)
  have hsum : ∑ m ∈ univ \ {j}, (F.filter fun v => v m = u m).card = q - 1 := by
    have hl : l ∈ univ \ ({j} : Finset (Fin (q + 1))) := by simp [Ne.symm hjl]
    rw [sum_ite_erase _ hl]
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
      omega
    · intro m hm
      have hmj : m ≠ j := by simpa using hm
      split_ifs with hml
      · subst hml
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv
        exact fun h => hb ((mem_filter.1 hv).2.2.symm.trans h)
      · rw [filter_filter]
        refine Eq.trans ?_ (card_filter_three hL hq hjl (Ne.symm hmj) (Ne.symm hml) (u j) b (u m))
        congr 1
        exact filter_congr fun v _ => by tauto
  have key : (F.filter fun v => agr u v \ {j} = ∅).card = 1 := by omega
  rw [filter_filter] at key
  refine Eq.trans ?_ key
  congr 1
  refine filter_congr fun v _ => ?_
  rw [sdiff_eq_empty_iff_subset, agr_eq_singleton_iff, subset_singleton_iff]
  constructor
  · rintro ⟨hvl, h1, h2⟩
    refine ⟨⟨h1.symm, hvl⟩, ?_⟩
    right
    rw [agr_eq_singleton_iff]
    exact ⟨h1, h2⟩
  · rintro ⟨⟨h1, hvl⟩, h | h⟩
    · exact absurd (mem_agr.2 h1.symm) (h ▸ notMem_empty j)
    · exact ⟨hvl, agr_eq_singleton_iff.1 h⟩

/-- **F1.** Exactly `q − 1` circles touch the circle `u` at the point `(j, u j)`. -/
theorem card_touch_at (hL : IsOA 3 L) (hq : 2 ≤ q) {u : Fin (q + 1) → Fin q} (hu : u ∈ L)
    (j : Fin (q + 1)) : (L.filter fun v => agr u v = {j}).card = q - 1 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin (q + 1), l ≠ j := ⟨if j = 0 then 1 else 0, by
    split_ifs with h
    · subst h; exact Fin.ne_of_val_ne (by simp; omega)
    · exact Ne.symm h⟩
  rw [card_eq_sum_card_fiberwise (f := fun v => v l) (t := univ) (fun _ _ => mem_univ _)]
  have hu' : u l ∈ (univ : Finset (Fin q)) := mem_univ _
  rw [sum_ite_erase _ hu']
  · simp
  · intro b _
    rw [filter_filter]
    split_ifs with hb
    · subst hb
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro v - ⟨h1, h2⟩
      exact hl ((agr_eq_singleton_iff.1 h1).2 l h2.symm)
    · refine Eq.trans ?_ (card_touch_at_through hL hq hu (Ne.symm hl) hb)
      congr 1
      exact filter_congr fun v _ => and_comm

/-- Through a point `(l, b)` not on the circle `u` pass exactly `|M|` circles that touch `u` at a
point of a column of `M` (with `l ∉ M`). -/
theorem card_touch_through_mem (hL : IsOA 3 L) (hq : 2 ≤ q) {u : Fin (q + 1) → Fin q}
    (hu : u ∈ L) {l : Fin (q + 1)} {b : Fin q} (hb : b ≠ u l) (M : Finset (Fin (q + 1)))
    (hM : l ∉ M) : (L.filter fun v => v l = b ∧ ∃ m ∈ M, agr u v = {m}).card = M.card := by
  have : (L.filter fun v => v l = b ∧ ∃ m ∈ M, agr u v = {m}) =
      M.biUnion fun m => L.filter fun v => v l = b ∧ agr u v = {m} := by
    ext v; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hv, hvl, m, hm, h⟩; exact ⟨m, hm, hv, hvl, h⟩
    · rintro ⟨m, hm, hv, hvl, h⟩; exact ⟨hv, hvl, m, hm, h⟩
  rw [this, card_biUnion]
  · rw [sum_congr rfl fun m hm => card_touch_at_through hL hq hu
      (by rintro rfl; exact hM hm) hb]
    simp
  · intro m _ m' _ hmm'
    rw [Function.onFun, disjoint_filter]
    rintro v - ⟨-, h⟩ ⟨-, h'⟩
    rw [h] at h'
    exact hmm' (singleton_injective h')

/-- Through a point `(l, b)` not on the circle `u` pass exactly `q` circles touching `u`. -/
theorem card_touch_through (hL : IsOA 3 L) (hq : 2 ≤ q) {u : Fin (q + 1) → Fin q} (hu : u ∈ L)
    {l : Fin (q + 1)} {b : Fin q} (hb : b ≠ u l) :
    (L.filter fun v => v l = b ∧ Touch u v).card = q := by
  have := card_touch_through_mem hL hq hu hb (univ.erase l) (notMem_erase l univ)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
  refine Eq.trans ?_ this
  congr 1
  refine filter_congr fun v _ => ?_
  rw [touch_iff]
  constructor
  · rintro ⟨hvl, m, hm⟩
    refine ⟨hvl, m, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩, hm⟩
    subst h
    exact hb (hvl ▸ ((agr_eq_singleton_iff.1 hm).1)).symm
  · rintro ⟨hvl, m, -, hm⟩
    exact ⟨hvl, m, hm⟩

end LaguerreArcs
