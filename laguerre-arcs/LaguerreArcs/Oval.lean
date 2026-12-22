/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Rules

/-!
# Pencils and ovals at a point (F1, F2; Dot 1.1, 1.2)

Fix the point `P = (g, a)`. In the derived affine plane at `P` (points off the generator `g`,
lines the circles through `P` and the other generators), a word `X` whose points off `g` meet every
circle through `P` at most twice, with exactly one circle through `P` meeting it off `g` only at a
given point, is an oval together with the point at infinity of the generators (`IsOvalAt`). Both a
circle not through `P` (`isOvalAt_of_ne`, `Local.lean`) and a `(q + 1)`-arc through `P`
(`isOvalAt_arc`, `ArcT.lean`, T(a)) are ovals at `P`.

* `pencil L g a C`: the circles through `P` that equal `C` or touch it at `P` (a parallel class
  of the derived plane): `card_pencil` (`q` circles), `card_pencil_filter` (every point off `g`
  lies on exactly one of them; F1).
* `IsOvalAt.card_tangents`: an oval at `P` has `q` tangents through `P`.
* `IsOvalAt.card_pencil_tangents` (F2 with K1): for odd `q`, every pencil contains exactly one
  tangent of an oval: at least one by parity, exactly one by double counting.
* `IsOvalAt.tangent_pair` (first half of T(b), K2): two different tangents do not touch at `P`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ} {L : Finset (Fin (q + 1) → Fin q)}

/-- The touching pencil at `P = (g, a)` of the circle `C` through `P`. -/
def pencil (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (a : Fin q)
    (C : Fin (q + 1) → Fin q) : Finset (Fin (q + 1) → Fin q) :=
  L.filter fun D => D g = a ∧ (D = C ∨ agr C D = {g})

theorem mem_pencil {g : Fin (q + 1)} {a : Fin q} {C D : Fin (q + 1) → Fin q} :
    D ∈ pencil L g a C ↔ D ∈ L ∧ D g = a ∧ (D = C ∨ agr C D = {g}) := by
  simp [pencil]

theorem pencil_symm {g : Fin (q + 1)} {a : Fin q} {C D : Fin (q + 1) → Fin q} (hC : C ∈ L)
    (hCa : C g = a) (hD : D ∈ L) : D ∈ pencil L g a C ↔ C ∈ pencil L g a D := by
  rw [mem_pencil, mem_pencil]
  constructor
  · rintro ⟨-, -, h | h⟩
    · subst h; exact ⟨hC, hCa, Or.inl rfl⟩
    · exact ⟨hC, hCa, Or.inr (by rw [agr_comm]; exact h)⟩
  · rintro ⟨-, -, h | h⟩
    · subst h
      exact ⟨hC, hCa, Or.inl rfl⟩
    · refine ⟨hD, ?_, Or.inr (by rw [agr_comm]; exact h)⟩
      rw [← hCa]; exact (agr_eq_singleton_iff.1 h).1

/-- Every point `(l, b)` off `g` lies on exactly one circle of a pencil (F1). -/
theorem card_pencil_filter (hL : IsOA 3 L) (hq : 2 ≤ q) {g : Fin (q + 1)} {a : Fin q}
    {C : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) {l : Fin (q + 1)} (hl : l ≠ g)
    (b : Fin q) : ((pencil L g a C).filter fun D => D l = b).card = 1 := by
  by_cases hb : b = C l
  · rw [card_eq_one]
    refine ⟨C, ?_⟩
    ext D
    simp only [mem_filter, mem_pencil, mem_singleton]
    constructor
    · rintro ⟨⟨-, -, h | h⟩, hDl⟩
      · exact h
      · exact absurd ((agr_eq_singleton_iff.1 h).2 l (hb ▸ hDl).symm) hl
    · rintro rfl; exact ⟨⟨hC, hCa, Or.inl rfl⟩, hb.symm⟩
  · refine Eq.trans ?_ (card_touch_at_through hL hq hC (Ne.symm hl) hb)
    congr 1
    ext D
    simp only [mem_filter, mem_pencil]
    constructor
    · rintro ⟨⟨hD, -, h | h⟩, hDl⟩
      · subst h; exact absurd hDl.symm hb
      · exact ⟨hD, hDl, h⟩
    · rintro ⟨hD, hDl, h⟩
      refine ⟨⟨hD, ?_, Or.inr h⟩, hDl⟩
      rw [← hCa]; exact ((agr_eq_singleton_iff.1 h).1).symm

/-- A pencil has `q` circles. -/
theorem card_pencil (hL : IsOA 3 L) (hq : 2 ≤ q) {g : Fin (q + 1)} {a : Fin q}
    {C : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) : (pencil L g a C).card = q := by
  have : pencil L g a C = insert C (L.filter fun D => agr C D = {g}) := by
    ext D
    simp only [mem_pencil, mem_insert, mem_filter]
    constructor
    · rintro ⟨hD, -, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hD, h⟩
    · rintro (rfl | ⟨hD, h⟩)
      · exact ⟨hC, hCa, Or.inl rfl⟩
      · exact ⟨hD, by rw [← hCa]; exact ((agr_eq_singleton_iff.1 h).1).symm, Or.inr h⟩
  rw [this, card_insert_of_notMem, card_touch_at hL hq hC]
  · omega
  · simp only [mem_filter, agr_self, not_and]
    intro _ h
    have := congrArg card h
    simp at this
    omega

/-- `X` is an oval at `P = (g, a)`: every circle through `P` meets `X` off `g` at most twice, and
at each point `(l, X l)`, `l ≠ g`, exactly one circle through `P` meets `X` off `g` only there. -/
structure IsOvalAt (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (a : Fin q)
    (X : Fin (q + 1) → Fin q) : Prop where
  le_two : ∀ D ∈ L, D g = a → ((agr D X).erase g).card ≤ 2
  one : ∀ l, l ≠ g → (L.filter fun D => D g = a ∧ (agr D X).erase g = {l}).card = 1

/-- The tangents of `X` through `P`: the circles through `P` meeting `X` off `g` exactly once. -/
def tangents (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (a : Fin q)
    (X : Fin (q + 1) → Fin q) : Finset (Fin (q + 1) → Fin q) :=
  L.filter fun D => D g = a ∧ ((agr D X).erase g).card = 1

theorem mem_tangents {g : Fin (q + 1)} {a : Fin q} {X D : Fin (q + 1) → Fin q} :
    D ∈ tangents L g a X ↔ D ∈ L ∧ D g = a ∧ ((agr D X).erase g).card = 1 := by
  simp [tangents]

/-- Two tangents of an oval with the same point of contact are equal. -/
theorem IsOvalAt.eq_of_contact {g : Fin (q + 1)} {a : Fin q} {X : Fin (q + 1) → Fin q}
    (hX : IsOvalAt L g a X) {D D' : Fin (q + 1) → Fin q} {l : Fin (q + 1)} (hl : l ≠ g)
    (hD : D ∈ L) (hDa : D g = a) (hD' : D' ∈ L) (hD'a : D' g = a)
    (h1 : (agr D X).erase g = {l}) (h2 : (agr D' X).erase g = {l}) : D = D' := by
  obtain ⟨E, hE⟩ := card_eq_one.1 (hX.one l hl)
  have m1 : D ∈ ({E} : Finset _) := hE ▸ mem_filter.2 ⟨hD, hDa, h1⟩
  have m2 : D' ∈ ({E} : Finset _) := hE ▸ mem_filter.2 ⟨hD', hD'a, h2⟩
  rw [mem_singleton.1 m1, mem_singleton.1 m2]

/-- An oval at `P` has `q` tangents through `P`, one at each of its points off `g`. -/
theorem IsOvalAt.card_tangents {g : Fin (q + 1)} {a : Fin q} {X : Fin (q + 1) → Fin q}
    (hX : IsOvalAt L g a X) : (tangents L g a X).card = q := by
  have : tangents L g a X = (univ.erase g).biUnion fun l =>
      L.filter fun D => D g = a ∧ (agr D X).erase g = {l} := by
    ext D
    simp only [mem_tangents, mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hD, hDa, h⟩
      obtain ⟨l, hl⟩ := card_eq_one.1 h
      refine ⟨l, fun hlg => ?_, hD, hDa, hl⟩
      have : l ∈ (agr D X).erase g := hl ▸ mem_singleton_self l
      exact (mem_erase.1 this).1 hlg
    · rintro ⟨l, -, hD, hDa, hl⟩
      exact ⟨hD, hDa, by rw [hl, card_singleton]⟩
  rw [this, card_biUnion]
  · rw [sum_congr rfl fun l hl => hX.one l (ne_of_mem_erase hl)]
    simp
  · intro l _ l' _ hll'
    rw [Function.onFun, disjoint_filter]
    rintro D - ⟨-, h⟩ ⟨-, h'⟩
    rw [h] at h'
    exact hll' (singleton_injective h')

/-- Parity of the number of ones of a `{0, 1, 2}`-valued function. -/
theorem card_filter_eq_one_mod_two {α : Type*} (F : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ F, f x ≤ 2) : (F.filter fun x => f x = 1).card % 2 = (∑ x ∈ F, f x) % 2 := by
  have := card_filter_one_one_mod_two F f (fun _ => 1) hf (fun _ _ => by omega)
  simpa using this

/-- **F2 (with K1).** For odd `q`, every pencil at `P` contains exactly one tangent of an oval at
`P`. -/
theorem IsOvalAt.card_pencil_tangents (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q)
    {g : Fin (q + 1)} {a : Fin q} {X : Fin (q + 1) → Fin q} (hX : IsOvalAt L g a X)
    {C : Fin (q + 1) → Fin q} (hC : C ∈ L) (hCa : C g = a) :
    ((pencil L g a C).filter fun D => D ∈ tangents L g a X).card = 1 := by
  set Z := L.filter fun C => C g = a with hZ
  -- in every pencil, the number of tangents is odd
  have hpos : ∀ C ∈ Z, 1 ≤ ((pencil L g a C).filter fun D => D ∈ tangents L g a X).card := by
    intro C hC
    obtain ⟨hCL, hCa⟩ := mem_filter.1 hC
    have hsum : ∑ D ∈ pencil L g a C, ((agr D X).erase g).card = q := by
      simp_rw [card_erase_agr]
      rw [sum_comm, sum_congr rfl (g := fun _ => 1)]
      · simp
      · intro l hl
        rw [← card_filter]
        exact card_pencil_filter hL hq hCL hCa (ne_of_mem_erase hl) (X l)
    have hpar := card_filter_eq_one_mod_two (pencil L g a C) (fun D => ((agr D X).erase g).card)
      (fun D hD => by
        obtain ⟨hDL, hDa, -⟩ := mem_pencil.1 hD
        exact hX.le_two D hDL hDa)
    rw [hsum, Nat.odd_iff.1 hodd] at hpar
    have : ((pencil L g a C).filter fun D => D ∈ tangents L g a X) =
        (pencil L g a C).filter fun D => ((agr D X).erase g).card = 1 := by
      refine filter_congr fun D hD => ?_
      obtain ⟨hDL, hDa, -⟩ := mem_pencil.1 hD
      rw [mem_tangents]
      exact ⟨fun h => h.2.2, fun h => ⟨hDL, hDa, h⟩⟩
    rw [this]
    omega
  -- double counting over all pencils
  have hdc : ∑ C ∈ Z, ((pencil L g a C).filter fun D => D ∈ tangents L g a X).card = q * q := by
    have : ∀ C ∈ Z, ((pencil L g a C).filter fun D => D ∈ tangents L g a X) =
        (tangents L g a X).filter fun D => D ∈ pencil L g a C := by
      intro C _
      ext D
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [show ∑ C ∈ Z, ((pencil L g a C).filter fun D => D ∈ tangents L g a X).card =
        ∑ C ∈ Z, ((tangents L g a X).filter fun D => D ∈ pencil L g a C).card from
        sum_congr rfl fun C hC => by rw [this C hC], sum_card_filter_comm]
    rw [sum_congr rfl (g := fun _ => q), sum_const, hX.card_tangents, smul_eq_mul]
    intro D hD
    obtain ⟨hDL, hDa, -⟩ := mem_tangents.1 hD
    refine Eq.trans ?_ (card_pencil hL hq hDL hDa)
    congr 1
    ext C
    simp only [mem_filter, hZ]
    constructor
    · rintro ⟨⟨hCL, hCa⟩, h⟩
      exact (pencil_symm hCL hCa hDL).1 h
    · intro h
      obtain ⟨hCL, hCa, -⟩ := mem_pencil.1 h
      exact ⟨⟨hCL, hCa⟩, (pencil_symm hCL hCa hDL).2 h⟩
  have hZc : Z.card = q ^ 2 := card_filter_one hL hq g a
  have heq : ∑ C ∈ Z, 1 = ∑ C ∈ Z, ((pencil L g a C).filter fun D => D ∈ tangents L g a X).card := by
    rw [hdc, sum_const, hZc, smul_eq_mul, mul_one, sq]
  exact ((sum_eq_sum_iff_of_le hpos).1 heq C (mem_filter.2 ⟨hC, hCa⟩)).symm

/-- Two different tangents of an oval at `P` do not touch at `P` (K2). -/
theorem IsOvalAt.tangent_pair (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)}
    {a : Fin q} {X : Fin (q + 1) → Fin q} (hX : IsOvalAt L g a X) {D D' : Fin (q + 1) → Fin q}
    (hD : D ∈ tangents L g a X) (hD' : D' ∈ tangents L g a X) (hne : D ≠ D') :
    agr D D' ≠ {g} := by
  intro h
  obtain ⟨hDL, hDa, -⟩ := mem_tangents.1 hD
  have hc := hX.card_pencil_tangents hL hq hodd hDL hDa
  have m1 : D ∈ (pencil L g a D).filter fun E => E ∈ tangents L g a X :=
    mem_filter.2 ⟨mem_pencil.2 ⟨hDL, hDa, Or.inl rfl⟩, hD⟩
  have m2 : D' ∈ (pencil L g a D).filter fun E => E ∈ tangents L g a X := by
    obtain ⟨hD'L, hD'a, -⟩ := mem_tangents.1 hD'
    exact mem_filter.2 ⟨mem_pencil.2 ⟨hD'L, hD'a, Or.inr h⟩, hD'⟩
  obtain ⟨E, hE⟩ := card_eq_one.1 hc
  rw [hE] at m1 m2
  exact hne ((mem_singleton.1 m1).trans (mem_singleton.1 m2).symm)

end LaguerreArcs
