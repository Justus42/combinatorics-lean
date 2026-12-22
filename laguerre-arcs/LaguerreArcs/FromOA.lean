/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.Tangent

/-!
# From the orthogonal-array form to an axiomatic Laguerre plane (sanity check of the definition)

An orthogonal array `L` of strength 3 and index 1 on `q + 1` columns over `Fin q`, `q ≥ 2`, gives a
Laguerre plane in the sense of `LaguerrePlane` (`LaguerrePlane.ofIsOA`): points `(j, a)`, two points
parallel iff they have the same column, and the circle of the word `w ∈ L` is its graph
`{(j, w j)}` (`circ w`).

* (L1) is `IsOA 3`; (L3) holds because a graph meets every column once;
* (L2) is `card_touch_at_through` (`Tangent.lean`): through a point off a circle and not parallel to
  the point `(j, u j)` of the circle `u` there is exactly one circle `v` with `agr u v = {j}`;
* (L4): a circle has `q + 1 ≥ 3` points, and a point `(0, b)` with `b ≠ w 0` is not on it.

The plane is finite of order `q` (`isFiniteOfOrder_ofIsOA`), and the graph of a `(q + 1)`-arc `K`
in the sense of `IsArc` is a `(q + 1)`-arc in the sense of `LaguerrePlane.IsArc`
(`isArc_ofIsOA`). Used in `Additional.lean` to show that the hypotheses of `no_arc_laguerrePlane`
are satisfiable (`q = 3`) and that Laguerre planes of order 7 exist in the axiomatic sense.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ}

/-- The graph of a word: the circle of the word `w`. -/
def circ {n : ℕ} (w : Fin n → Fin q) : Set (Fin n × Fin q) := {p | w p.1 = p.2}

@[simp] theorem mem_circ {n : ℕ} {w : Fin n → Fin q} {p : Fin n × Fin q} :
    p ∈ circ w ↔ w p.1 = p.2 := Iff.rfl

theorem circ_eq_coe {n : ℕ} (w : Fin n → Fin q) :
    circ w = ↑(univ.image fun j => (j, w j)) := by
  ext ⟨i, a⟩
  simp [circ, eq_comm]

theorem encard_circ {n : ℕ} (w : Fin n → Fin q) : (circ w).encard = n := by
  rw [circ_eq_coe, Set.encard_coe_eq_coe_finsetCard,
    card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).1]
  simp

theorem circ_injective {n : ℕ} : Function.Injective (circ (n := n) (q := q)) := by
  intro w w' h
  funext j
  have : (j, w j) ∈ circ w' := h ▸ (show (j, w j) ∈ circ w from rfl)
  exact (mem_circ.1 this).symm

/-- Two graphs meet exactly in the point `(j, u j)` iff the words agree exactly in column `j`. -/
theorem inter_circ_eq_singleton_iff {n : ℕ} {u v : Fin n → Fin q} {j : Fin n} :
    circ u ∩ circ v = {(j, u j)} ↔ agr u v = {j} := by
  rw [agr_eq_singleton_iff]
  constructor
  · intro h
    have hj : (j, u j) ∈ circ u ∩ circ v := h ▸ rfl
    refine ⟨hj.2.symm, fun m hm => ?_⟩
    have : (m, u m) ∈ circ u ∩ circ v := ⟨rfl, by simp [hm]⟩
    rw [h] at this
    exact (Prod.ext_iff.1 this).1
  · rintro ⟨hj, hm⟩
    ext ⟨i, a⟩
    simp only [Set.mem_inter_iff, mem_circ, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl := hm i (h1.trans h2.symm)
      exact ⟨rfl, h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, hj.symm⟩

namespace LaguerrePlane

variable {L : Finset (Fin (q + 1) → Fin q)}

theorem three_points_ofIsOA (hL : IsOA 3 L) (p₁ p₂ p₃ : Fin (q + 1) × Fin q)
    (h₁₂ : ¬ p₁.1 = p₂.1) (h₁₃ : ¬ p₁.1 = p₃.1) (h₂₃ : ¬ p₂.1 = p₃.1) :
    ∃! c, c ∈ circ '' (L : Set (Fin (q + 1) → Fin q)) ∧ p₁ ∈ c ∧ p₂ ∈ c ∧ p₃ ∈ c := by
  set a : Fin (q + 1) → Fin q := fun j => if j = p₁.1 then p₁.2 else if j = p₂.1 then p₂.2 else p₃.2
  have hS : ({p₁.1, p₂.1, p₃.1} : Finset (Fin (q + 1))).card = 3 :=
    card_eq_three.2 ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩
  have ha₁ : a p₁.1 = p₁.2 := by simp [a]
  have ha₂ : a p₂.1 = p₂.2 := by simp [a, Ne.symm h₁₂]
  have ha₃ : a p₃.1 = p₃.2 := by simp [a, Ne.symm h₁₃, Ne.symm h₂₃]
  obtain ⟨w, ⟨hw, hwa⟩, huniq⟩ := hL _ hS a
  refine ⟨circ w, ⟨⟨w, hw, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · simpa [ha₁] using hwa p₁.1 (by simp)
  · simpa [ha₂] using hwa p₂.1 (by simp)
  · simpa [ha₃] using hwa p₃.1 (by simp)
  · rintro c ⟨⟨w', hw', rfl⟩, h₁, h₂, h₃⟩
    rw [huniq w' ⟨hw', ?_⟩]
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [ha₁]; exact h₁
    · rw [ha₂]; exact h₂
    · rw [ha₃]; exact h₃

theorem touching_ofIsOA (hL : IsOA 3 L) (hq : 2 ≤ q) :
    ∀ c ∈ circ '' (L : Set (Fin (q + 1) → Fin q)), ∀ p ∈ c, ∀ r ∉ c, ¬ p.1 = r.1 →
      ∃! d, d ∈ circ '' (L : Set (Fin (q + 1) → Fin q)) ∧ r ∈ d ∧ c ∩ d = {p} := by
  rintro c ⟨u, hu, rfl⟩ p hp r hr hpr
  have hp' : p = (p.1, u p.1) := Prod.ext rfl (mem_circ.1 hp).symm
  have hb : r.2 ≠ u r.1 := fun h => hr (mem_circ.2 h.symm)
  obtain ⟨v, hv⟩ := card_eq_one.1 (card_touch_at_through hL hq hu hpr hb)
  have hvmem : v ∈ L.filter fun v => v r.1 = r.2 ∧ agr u v = {p.1} := hv ▸ mem_singleton_self v
  obtain ⟨hvL, hvr, hvagr⟩ := mem_filter.1 hvmem
  refine ⟨circ v, ⟨⟨v, hvL, rfl⟩, mem_circ.2 hvr, ?_⟩, ?_⟩
  · rw [hp', inter_circ_eq_singleton_iff]
    exact hvagr
  · rintro d ⟨⟨v', hv', rfl⟩, hrd, hcd⟩
    rw [hp', inter_circ_eq_singleton_iff] at hcd
    have : v' ∈ L.filter fun v => v r.1 = r.2 ∧ agr u v = {p.1} :=
      mem_filter.2 ⟨hv', mem_circ.1 hrd, hcd⟩
    rw [hv, mem_singleton] at this
    rw [this]

theorem meets_generator_ofIsOA :
    ∀ c ∈ circ '' (L : Set (Fin (q + 1) → Fin q)), ∀ p : Fin (q + 1) × Fin q,
      ∃! r, p.1 = r.1 ∧ r ∈ c := by
  rintro c ⟨w, -, rfl⟩ p
  refine ⟨(p.1, w p.1), ⟨rfl, rfl⟩, ?_⟩
  rintro r ⟨h1, h2⟩
  exact Prod.ext h1.symm (by rw [← mem_circ.1 h2, h1])

theorem rich_ofIsOA (hL : IsOA 3 L) (hq : 2 ≤ q) :
    ∃ c ∈ circ '' (L : Set (Fin (q + 1) → Fin q)), 3 ≤ c.encard ∧ ∃ p, p ∉ c := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (q + 1)))) (n := 3)
    (by simp; omega)
  obtain ⟨w, ⟨hw, -⟩, -⟩ := hL S hS fun _ => ⟨0, by omega⟩
  refine ⟨circ w, ⟨w, hw, rfl⟩, ?_, ?_⟩
  · rw [encard_circ]
    exact_mod_cast (show 3 ≤ q + 1 by omega)
  · obtain ⟨b, hb⟩ : ∃ b : Fin q, b ≠ w 0 :=
      if h : w 0 = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm h⟩
    exact ⟨(0, b), fun h => hb (mem_circ.1 h).symm⟩

end LaguerrePlane

/-- **The Laguerre plane of an orthogonal array** of strength 3 and index 1 on `q + 1` columns
over `Fin q`, `q ≥ 2`: points `(j, a)`, parallel iff in the same column, circles the graphs of the
words. -/
def LaguerrePlane.ofIsOA (L : Finset (Fin (q + 1) → Fin q)) (hL : IsOA 3 L) (hq : 2 ≤ q) :
    LaguerrePlane (Fin (q + 1) × Fin q) where
  circles := circ '' (L : Set (Fin (q + 1) → Fin q))
  Par p r := p.1 = r.1
  par_equivalence := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  three_points := LaguerrePlane.three_points_ofIsOA hL
  touching := LaguerrePlane.touching_ofIsOA hL hq
  meets_generator := LaguerrePlane.meets_generator_ofIsOA
  rich := LaguerrePlane.rich_ofIsOA hL hq

namespace LaguerrePlane

variable {L : Finset (Fin (q + 1) → Fin q)}

theorem generator_ofIsOA (hL : IsOA 3 L) (hq : 2 ≤ q) (p : Fin (q + 1) × Fin q) :
    (ofIsOA L hL hq).generator p = ↑(univ.image fun b : Fin q => (p.1, b)) := by
  ext ⟨i, a⟩
  simp [generator, ofIsOA, eq_comm]

/-- The plane of an orthogonal array is finite of order `q`. -/
theorem isFiniteOfOrder_ofIsOA (hL : IsOA 3 L) (hq : 2 ≤ q) :
    (ofIsOA L hL hq).IsFiniteOfOrder q := by
  refine ⟨Set.toFinite _, fun p => ?_⟩
  rw [generator_ofIsOA, Set.encard_coe_eq_coe_finsetCard,
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2]
  simp

/-- The graph of a `(q + 1)`-arc of the orthogonal array is a `(q + 1)`-arc of its plane. -/
theorem isArc_ofIsOA (hL : IsOA 3 L) (hq : 2 ≤ q) {K : Fin (q + 1) → Fin q}
    (hK : LaguerreArcs.IsArc L K) : (ofIsOA L hL hq).IsArc (q + 1) (circ K) := by
  refine ⟨encard_circ K, ?_, ?_⟩
  · intro p hp r hr hpr hpar
    apply hpr
    exact Prod.ext hpar (by rw [← mem_circ.1 hp, ← mem_circ.1 hr]; exact congrArg K hpar)
  · rintro c ⟨w, hw, rfl⟩
    have hsub : circ w ∩ circ K ⊆ ↑((agr w K).image fun j => (j, w j)) := by
      rintro ⟨i, a⟩ ⟨h1, h2⟩
      simp only [mem_circ] at h1 h2
      simp only [coe_image, Set.mem_image, mem_coe, mem_agr, Prod.mk.injEq]
      exact ⟨i, h1.trans h2.symm, rfl, h1⟩
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le.trans (hK w hw)

end LaguerrePlane

end LaguerreArcs
