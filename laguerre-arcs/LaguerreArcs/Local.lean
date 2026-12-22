/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Oval

/-!
# Counts at `P` (Lemma V; Dot 2.1, 2.2)

Fix `P = (g, a)`; `𝓔` is the set of circles not through `P`. For circles `C`, `C'`, `C₁`, `C₂`, `C₃`
through `P`:

* `isOvalAt_of_ne`: a circle not through a point is an oval at that point.
* `card_touch_off_le` (V(a), upper bound): at most `q (q − 1)` circles of `𝓔` touch `C`.
* `le_card_common_touch` (V(b), lower bound): if `C ≠ C'` do not touch at `P`, at least `q − 1`
  circles of `𝓔` touch both. Each point `Y` of `C` off `g` and off `C'` gives one: the tangent of
  the oval `C'` at `Y` in the pencil of `C` at `Y` (F2).
* `card_triple_touch_le` (replaces V(c)): at most one circle of `𝓔` touches three different
  circles through `P`; two would have three common touching circles through `P`, against F3.
  For Satz K this upper bound suffices (`Arith.lean`), so the Qvist property and the second half
  of T(b) are not needed.
* `card_touch_through_off_le` (V(d), upper bound): at most `q − 1` circles of `𝓔` pass through a
  given point `(l, b)`, `l ≠ g`, and touch `C`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ} {L : Finset (Fin (q + 1) → Fin q)}

/-- A circle not through the point `(j, b)` is an oval at `(j, b)`. -/
theorem isOvalAt_of_ne (hL : IsOA 3 L) (hq : 2 ≤ q) {C' : Fin (q + 1) → Fin q} (hC' : C' ∈ L)
    {j : Fin (q + 1)} {b : Fin q} (hb : C' j ≠ b) : IsOvalAt L j b C' where
  le_two D hD hDb := card_agr_erase_le_two hL hD hC' (by rintro rfl; exact hb hDb) j
  one l hl := by
    refine Eq.trans ?_ (card_touch_at_through hL hq hC' hl (Ne.symm hb))
    congr 1
    refine filter_congr fun D _ => and_congr_right fun hDb => ?_
    rw [agr_erase_of_ne (by rw [hDb]; exact Ne.symm hb), agr_comm]

/-- **V(a)**, upper bound: at most `q (q − 1)` circles not through `(g, a)` touch a circle `C`
through `(g, a)`. -/
theorem card_touch_off_le (hL : IsOA 3 L) (hq : 2 ≤ q) {g : Fin (q + 1)} {a : Fin q}
    {C : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) :
    ((L.filter fun E => E g ≠ a).filter fun E => Touch C E).card ≤ q * (q - 1) := by
  have hsub : ((L.filter fun E => E g ≠ a).filter fun E => Touch C E) ⊆
      (univ.erase g).biUnion fun j => L.filter fun E => agr C E = {j} := by
    intro E hE
    simp only [mem_filter] at hE
    obtain ⟨⟨hEL, hEa⟩, hT⟩ := hE
    obtain ⟨m, hm⟩ := touch_iff.1 hT
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter]
    refine ⟨m, ?_, hEL, hm⟩
    rintro rfl
    exact hEa (hCa ▸ (agr_eq_singleton_iff.1 hm).1.symm)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun j _ => card_touch_at hL hq hC j, sum_const, smul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- **V(b)**, lower bound: two different circles through `(g, a)` that do not touch there are
touched by at least `q − 1` common circles not through `(g, a)`. -/
theorem le_card_common_touch (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)}
    {a : Fin q} {C C' : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) (hC' : C' ∈ L)
    (hC'a : C' g = a) (hne : C ≠ C') (hnt : agr C C' ≠ {g}) :
    q - 1 ≤ ((L.filter fun E => E g ≠ a).filter fun E => Touch C E ∧ Touch C' E).card := by
  set S := (L.filter fun E => E g ≠ a).filter fun E => Touch C E ∧ Touch C' E with hS
  set J := univ \ agr C C' with hJ
  have hgC : g ∈ agr C C' := mem_agr.2 (hCa.trans hC'a.symm)
  -- every point of `C` off `g` and off `C'` gives a common touching circle
  have hex : ∀ j ∈ J, ∃ E ∈ S, agr C E = {j} := by
    intro j hj
    have hjC : C' j ≠ C j := fun h => (mem_sdiff.1 hj).2 (mem_agr.2 h.symm)
    have hX := isOvalAt_of_ne hL hq hC' hjC
    obtain ⟨D, hD⟩ := card_pos.1 (by
      rw [hX.card_pencil_tangents hL hq hodd hC rfl]; exact Nat.one_pos)
    obtain ⟨hDp, hDt0⟩ := mem_filter.1 hD
    obtain ⟨hDL, hDj, hDC⟩ := mem_pencil.1 hDp
    obtain ⟨-, -, hDt⟩ := mem_tangents.1 hDt0
    rw [agr_erase_of_ne (by rw [hDj]; exact Ne.symm hjC)] at hDt
    have hCD : agr C D = {j} := by
      rcases hDC with h | h
      · exfalso
        rw [h] at hDt
        apply hnt
        rw [eq_singleton_iff_unique_mem]
        refine ⟨hgC, fun m hm => ?_⟩
        obtain ⟨x, hx⟩ := card_eq_one.1 hDt
        have h1 : m ∈ ({x} : Finset _) := hx ▸ hm
        have h2 : g ∈ ({x} : Finset _) := hx ▸ hgC
        rw [mem_singleton.1 h1, mem_singleton.1 h2]
      · exact h
    refine ⟨D, ?_, hCD⟩
    simp only [hS, mem_filter]
    refine ⟨⟨hDL, fun hDa => ?_⟩, by simp [Touch, hCD], touch_comm.1 hDt⟩
    have : g ∈ agr C D := mem_agr.2 (hCa.trans hDa.symm)
    rw [hCD, mem_singleton] at this
    subst this
    exact (mem_sdiff.1 hj).2 hgC
  have hJc : q - 1 ≤ J.card := by
    rw [hJ, card_univ_sdiff, Fintype.card_fin]
    have := card_agr_le_two hL hC hC' hne
    omega
  refine hJc.trans ?_
  calc J.card = ∑ j ∈ J, 1 := by simp
    _ ≤ ∑ j ∈ J, (S.filter fun E => agr C E = {j}).card := sum_le_sum fun j hj => by
        obtain ⟨E, hE, h⟩ := hex j hj
        exact card_pos.2 ⟨E, mem_filter.2 ⟨hE, h⟩⟩
    _ = ∑ E ∈ S, (J.filter fun j => agr C E = {j}).card := sum_card_filter_comm _ _ _
    _ ≤ ∑ E ∈ S, 1 := sum_le_sum fun E _ => card_le_one.2 fun j hj j' hj' => by
        rw [(mem_filter.1 hj).2] at hj'
        exact singleton_injective (mem_filter.1 hj').2
    _ = S.card := by simp

/-- At most one circle not through `(g, a)` touches three different circles through `(g, a)`
(F3). -/
theorem card_triple_touch_le (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)}
    {a : Fin q} {S : Finset (Fin (q + 1) → Fin q)} (hS : S.card = 3)
    (hSL : ∀ C ∈ S, C ∈ L ∧ C g = a) :
    ((L.filter fun E => E g ≠ a).filter fun E => ∀ C ∈ S, Touch C E).card ≤ 1 := by
  refine card_le_one.2 fun E hE E' hE' => ?_
  simp only [mem_filter] at hE hE'
  by_contra hne
  have hsub : S ⊆ zset L g a E E' := fun C hC =>
    mem_zset.2 ⟨(hSL C hC).1, (hSL C hC).2, hE.2 C hC, hE'.2 C hC⟩
  have := (card_le_card hsub).trans (F3 hL hq hodd hE.1.1 hE'.1.1 hE.1.2 hE'.1.2 hne)
  omega

/-- **V(d)**, upper bound: at most `q − 1` circles not through `(g, a)` pass through `(l, b)`,
`l ≠ g`, and touch a circle `C` through `(g, a)`. -/
theorem card_touch_through_off_le (hL : IsOA 3 L) (hq : 2 ≤ q) {g : Fin (q + 1)} {a : Fin q}
    {C : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) {l : Fin (q + 1)} (hl : l ≠ g)
    (b : Fin q) :
    ((L.filter fun E => E g ≠ a).filter fun E => Touch C E ∧ E l = b).card ≤ q - 1 := by
  by_cases hb : b = C l
  · subst hb
    rw [← card_touch_at hL hq hC l]
    refine card_le_card fun E hE => ?_
    simp only [mem_filter] at hE ⊢
    obtain ⟨⟨hEL, -⟩, hT, hEl⟩ := hE
    obtain ⟨m, hm⟩ := touch_iff.1 hT
    refine ⟨hEL, ?_⟩
    rwa [← (agr_eq_singleton_iff.1 hm).2 l hEl.symm] at hm
  · set F := L.filter fun v => v l = b ∧ Touch C v with hF
    have hFc : F.card = q := card_touch_through hL hq hC hb
    have h1 : 1 ≤ (F.filter fun E => E g = a).card := by
      have h := card_touch_at_through hL hq hC (Ne.symm hl) hb
      obtain ⟨D, hD⟩ := card_pos.1 (by rw [h]; exact Nat.one_pos)
      obtain ⟨hDL, hDl, hDg⟩ := by simpa only [mem_filter] using hD
      refine card_pos.2 ⟨D, ?_⟩
      simp only [hF, mem_filter]
      exact ⟨⟨hDL, hDl, by simp [Touch, hDg]⟩, hCa ▸ ((agr_eq_singleton_iff.1 hDg).1).symm⟩
    have h2 := card_filter_add_card_filter_not (s := F) (p := fun E => E g = a)
    have h3 : ((L.filter fun E => E g ≠ a).filter fun E => Touch C E ∧ E l = b) =
        F.filter fun E => ¬ E g = a := by
      simp only [hF, filter_filter]
      exact filter_congr fun E _ => by tauto
    rw [h3]
    omega

end LaguerreArcs
