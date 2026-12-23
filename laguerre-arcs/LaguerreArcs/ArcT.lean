/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Local

/-!
# Tangents of an arc (Lemma T) and parity (Lemma P; Dot 2.3, 2.4)

Let `K` be a `(q + 1)`-arc and `P = (g, K g)`.

* `isOvalAt_arc` (T(a)): `K` is an oval at `P`. Every circle through `P` meets `K` off `g` at
  most twice, and for `l ≠ g` exactly one circle through `P` meets `K` off `g` only in
  `(l, K l)`: of the `q` circles through `P` and `(l, K l)`, each other point of `K` off `g`
  takes one, different points different ones (fan lemma).
  Hence `T = tangents L g (K g) K` has `q` circles (`IsOvalAt.card_tangents`), and two different
  circles of `T` do not touch at `P` (`IsOvalAt.tangent_pair`).
* `parity` (Lemma P): for a circle `E` not through `P`, the number of circles of `T` touching `E`
  has the parity of the number of common points of `E` and `K`. This is the mixed sum
  (`mixed_sum`) with `A = K`, `B = E`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ} {L : Finset (Fin (q + 1) → Fin q)}

theorem card_agr_le_three {K : Fin (q + 1) → Fin q} (hK : IsArc L K) {w : Fin (q + 1) → Fin q}
    (hw : w ∈ L) : (agr w K).card ≤ 3 :=
  hK w hw

/-- **T(a).** A `(q + 1)`-arc is an oval at each of its points. -/
theorem isOvalAt_arc (hL : IsOA 3 L) (hq : 2 ≤ q) {K : Fin (q + 1) → Fin q} (hK : IsArc L K)
    (g : Fin (q + 1)) : IsOvalAt L g (K g) K where
  le_two D hD hDg := by
    have := card_agr_le_three hK hD
    rw [card_erase_of_mem (mem_agr.2 hDg)]
    omega
  one l hl := by
    set J : Finset (Fin (q + 1)) := {g, l} with hJ
    set F := L.filter fun D => D g = K g ∧ D l = K l with hF
    have hJsub : ∀ D ∈ F, J ⊆ agr K D := by
      intro D hD
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hD
      intro m hm
      simp only [hJ, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_agr.2 h1.symm
      · exact mem_agr.2 h2.symm
    have hJc : J.card = 2 := card_pair (Ne.symm hl)
    have hfan := card_fan K J F fun D hD => by
      have h3 := card_agr_le_three hK (mem_filter.1 hD).1
      rw [agr_comm] at h3
      rw [card_sdiff_of_subset (hJsub D hD)]
      omega
    have hFc : F.card = q := card_filter_two hL hq (Ne.symm hl) (K g) (K l)
    have hsum : ∑ m ∈ univ \ J, (F.filter fun v => v m = K m).card = q - 1 := by
      rw [sum_congr rfl fun m hm => ?_, sum_const, smul_eq_mul, mul_one, card_univ_sdiff,
        Fintype.card_fin, hJc]
      · omega
      · have hm' : m ≠ g ∧ m ≠ l := by simpa [hJ, not_or] using hm
        rw [hF, filter_filter]
        refine Eq.trans ?_ (card_filter_three hL hq (Ne.symm hl) (Ne.symm hm'.1) (Ne.symm hm'.2)
          (K g) (K l) (K m))
        congr 1
        exact filter_congr fun v _ => and_assoc
    refine Eq.trans ?_ (show (F.filter fun v => agr K v \ J = ∅).card = 1 by omega)
    congr 1
    rw [hF, filter_filter]
    refine filter_congr fun D _ => ?_
    simp only [eq_singleton_iff_unique_mem, mem_erase, mem_agr, sdiff_eq_empty_iff_subset,
      subset_iff, hJ, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hDg, ⟨-, hDl⟩, h⟩
      refine ⟨⟨hDg, hDl⟩, fun m hm => ?_⟩
      by_cases hmg : m = g
      · exact Or.inl hmg
      · exact Or.inr (h m ⟨hmg, hm.symm⟩)
    · rintro ⟨⟨hDg, hDl⟩, h⟩
      refine ⟨hDg, ⟨hl, hDl⟩, fun m ⟨hmg, hm⟩ => ?_⟩
      rcases h hm.symm with h | h
      · exact absurd h hmg
      · exact h

/-- The common points of `K` and a word `E` with `E g ≠ K g`. -/
theorem agr_eq_filter_erase {K E : Fin (q + 1) → Fin q} {g : Fin (q + 1)} (h : E g ≠ K g) :
    agr E K = (univ.erase g).filter fun j => E j = K j := by
  ext j
  simp only [mem_agr, mem_filter, mem_erase, mem_univ, and_true]
  constructor
  · intro hj
    exact ⟨by rintro rfl; exact h hj, hj⟩
  · exact fun h => h.2

/-- **Lemma P.** For a circle `E` not through `P = (g, K g)`, the number of tangents of `K` at `P`
touching `E` has the parity of the number of common points of `E` and `K`. -/
theorem parity (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {K : Fin (q + 1) → Fin q}
    (hK : IsArc L K) {g : Fin (q + 1)} {E : Fin (q + 1) → Fin q} (hE : E ∈ L) (hEg : E g ≠ K g) :
    ((tangents L g (K g) K).filter fun C => Touch C E).card % 2 =
      ((univ.erase g).filter fun j => E j = K j).card % 2 := by
  have hX := isOvalAt_arc hL hq hK g
  have hset : ((tangents L g (K g) K).filter fun C => Touch C E) =
      (L.filter fun C => C g = K g).filter fun C =>
        ((agr C K).erase g).card = 1 ∧ ((agr C E).erase g).card = 1 := by
    simp only [tangents, filter_filter]
    refine filter_congr fun C _ => ?_
    constructor
    · rintro ⟨⟨hCg, h1⟩, h2⟩
      exact ⟨hCg, h1, by rwa [agr_erase_of_ne (by rw [hCg]; exact Ne.symm hEg)]⟩
    · rintro ⟨hCg, h1, h2⟩
      exact ⟨⟨hCg, h1⟩, by rwa [agr_erase_of_ne (by rw [hCg]; exact Ne.symm hEg)] at h2⟩
  have hle : ∀ C ∈ L.filter (fun C => C g = K g), ((agr C E).erase g).card ≤ 2 := by
    intro C hC
    obtain ⟨hCL, hCg⟩ := mem_filter.1 hC
    exact card_agr_erase_le_two hL hCL hE (by rintro rfl; exact hEg hCg) g
  rw [hset, card_filter_one_one_mod_two _ _ _
    (fun C hC => hX.le_two C (mem_filter.1 hC).1 (mem_filter.1 hC).2) hle,
    mixed_sum hL hq, agr_erase_of_ne (Ne.symm hEg), agr_comm, agr_eq_filter_erase hEg]
  have hq2 : q % 2 = 1 := Nat.odd_iff.1 hodd
  have hev : (q * (q - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self q)
  rw [Nat.add_mod, hev, add_zero, Nat.mod_mod, Nat.mul_mod, hq2, one_mul, Nat.mod_mod]

end LaguerreArcs
