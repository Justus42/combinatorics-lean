/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Tangent

/-!
# Rules (3), (4) and F3 (Dot 1.3)

Fix a generator `g`. For a symbol `x`, `zset L g x A B` is the set of circles through the point
`(g, x)` that touch both `A` and `B`.

* `mixed_sum`: `Σ_{C ∋ (g, x)} |agr C A ∖ g| · |agr C B ∖ g| = q |agr A B ∖ g| + q (q − 1)` for
  any two words `A`, `B` (also used for Lemma P).
* `card_filter_one_one_mod_two`: for values in `{0, 1, 2}`, the number of `x` with `f x = h x = 1`
  has the parity of `Σ f x h x`.
* `zset_card_mod_two` (`(*)`): for odd `q`, `|zset L g x A B| ≡ |agr A B ∖ g| (mod 2)`.
* `rule3`: for `A ≠ B` through the same point `(g, x')`, `x' ≠ x`: one common touching circle
  through `(g, x)` if `A`, `B` have a second common point, none if they touch.
* `rule4`: for `A` through `(g, x')` and `B` through `(g, x'')` (`x, x', x''` distinct): at most
  two common touching circles through `(g, x)`.
* `F3`: two different circles not through `(g, a)` have at most two common touching circles
  through `(g, a)`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ}

/-- The circles of `L` through `(g, x)` touching both `A` and `B`. -/
def zset (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (x : Fin q)
    (A B : Fin (q + 1) → Fin q) : Finset (Fin (q + 1) → Fin q) :=
  L.filter fun C => C g = x ∧ Touch C A ∧ Touch C B

theorem card_erase_agr {n : ℕ} (C A : Fin n → Fin q) (g : Fin n) :
    ((agr C A).erase g).card = ∑ l ∈ univ.erase g, if C l = A l then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext l
  simp [agr, and_comm]

/-- Parity of the number of common ones of two `{0, 1, 2}`-valued functions. -/
theorem card_filter_one_one_mod_two {α : Type*} (F : Finset α) (f h : α → ℕ)
    (hf : ∀ x ∈ F, f x ≤ 2) (hh : ∀ x ∈ F, h x ≤ 2) :
    (F.filter fun x => f x = 1 ∧ h x = 1).card % 2 = (∑ x ∈ F, f x * h x) % 2 := by
  rw [card_filter, sum_nat_mod, sum_nat_mod (f := fun x => f x * h x)]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have h1 := hf x hx
  have h2 := hh x hx
  generalize f x = a at *
  generalize h x = b at *
  interval_cases a <;> interval_cases b <;> simp

variable {L : Finset (Fin (q + 1) → Fin q)}

/-- **Mixed sum.** For any words `A`, `B`:
`Σ_{C ∈ L, C g = x} |agr C A ∖ g| · |agr C B ∖ g| = q |agr A B ∖ g| + q (q − 1)`. -/
theorem mixed_sum (hL : IsOA 3 L) (hq : 2 ≤ q) (g : Fin (q + 1)) (x : Fin q)
    (A B : Fin (q + 1) → Fin q) :
    ∑ C ∈ L.filter (fun C => C g = x), ((agr C A).erase g).card * ((agr C B).erase g).card =
      q * ((agr A B).erase g).card + q * (q - 1) := by
  simp_rw [card_erase_agr, sum_mul_sum]
  rw [sum_comm]
  have inner : ∀ l ∈ univ.erase g, ∀ m ∈ univ.erase g,
      ∑ C ∈ L.filter (fun C => C g = x),
        (if C l = A l then 1 else 0) * (if C m = B m then 1 else 0) =
      if l = m then (if A l = B l then q else 0) else 1 := by
    intro l hl m hm
    have hlg : l ≠ g := ne_of_mem_erase hl
    have hmg : m ≠ g := ne_of_mem_erase hm
    have : ∀ C : Fin (q + 1) → Fin q, (if C l = A l then 1 else 0) * (if C m = B m then 1 else 0) =
        if C l = A l ∧ C m = B m then 1 else 0 := fun C => by
      by_cases h1 : C l = A l <;> by_cases h2 : C m = B m <;> simp [h1, h2]
    simp_rw [this]
    rw [← card_filter, filter_filter]
    split_ifs with hlm hAB
    · subst hlm
      refine Eq.trans ?_ (card_filter_two hL hq (Ne.symm hlg) x (A l))
      congr 1
      exact filter_congr fun C _ => by constructor <;> intro h <;> simp_all
    · subst hlm
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro C - ⟨-, h1, h2⟩
      exact hAB (h1.symm.trans h2)
    · exact card_filter_three hL hq (Ne.symm hlg) (Ne.symm hmg) hlm x (A l) (B m)
  rw [sum_congr rfl fun l hl => sum_comm]
  rw [sum_congr rfl fun l hl => sum_congr rfl fun m hm => inner l hl m hm]
  have row : ∀ l ∈ univ.erase g, (∑ m ∈ univ.erase g,
      if l = m then (if A l = B l then q else 0) else 1) =
      (if A l = B l then q else 0) + (q - 1) := by
    intro l hl
    rw [← add_sum_erase _ _ hl, ite_eq_left rfl]
    congr 1
    rw [sum_congr rfl fun m hm => ite_eq_right (Ne.symm (ne_of_mem_erase hm)), sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem hl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  rw [sum_congr rfl row, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem card_agr_erase_le_two (hL : IsOA 3 L) {C A : Fin (q + 1) → Fin q} (hC : C ∈ L)
    (hA : A ∈ L) (hne : C ≠ A) (g : Fin (q + 1)) : ((agr C A).erase g).card ≤ 2 :=
  (card_erase_le).trans (card_agr_le_two hL hC hA hne)

theorem agr_erase_of_ne {C A : Fin (q + 1) → Fin q} {g : Fin (q + 1)} (h : C g ≠ A g) :
    (agr C A).erase g = agr C A :=
  erase_eq_of_notMem (by simpa using h)

/-- **(*)** For odd `q` and circles `A`, `B` not through `(g, x)`, the number of circles through
`(g, x)` touching both has the parity of the number of common points of `A`, `B` off `g`. -/
theorem zset_card_mod_two (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)}
    {x : Fin q} {A B : Fin (q + 1) → Fin q} (hA : A ∈ L) (hB : B ∈ L) (hAx : A g ≠ x)
    (hBx : B g ≠ x) : (zset L g x A B).card % 2 = ((agr A B).erase g).card % 2 := by
  have hz : zset L g x A B = (L.filter fun C => C g = x).filter fun C =>
      ((agr C A).erase g).card = 1 ∧ ((agr C B).erase g).card = 1 := by
    rw [zset, filter_filter]
    refine filter_congr fun C _ => ?_
    constructor
    · rintro ⟨hCx, h1, h2⟩
      refine ⟨hCx, ?_, ?_⟩
      · rwa [agr_erase_of_ne (hCx.symm ▸ hAx.symm)]
      · rwa [agr_erase_of_ne (hCx.symm ▸ hBx.symm)]
    · rintro ⟨hCx, h1, h2⟩
      refine ⟨hCx, ?_, ?_⟩
      · rwa [agr_erase_of_ne (hCx.symm ▸ hAx.symm)] at h1
      · rwa [agr_erase_of_ne (hCx.symm ▸ hBx.symm)] at h2
  have hle : ∀ D, D ∈ L → D g ≠ x → ∀ C ∈ L.filter (fun C => C g = x),
      ((agr C D).erase g).card ≤ 2 := by
    intro D hD hDx C hC
    obtain ⟨hCL, hCx⟩ := mem_filter.1 hC
    exact card_agr_erase_le_two hL hCL hD (fun h => hDx (h ▸ hCx)) g
  rw [hz, card_filter_one_one_mod_two _ _ _ (hle A hA hAx) (hle B hB hBx), mixed_sum hL hq]
  have hq2 : q % 2 = 1 := Nat.odd_iff.1 hodd
  have hev : (q * (q - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self q)
  rw [Nat.add_mod, hev, add_zero, Nat.mod_mod, Nat.mul_mod, hq2, one_mul, Nat.mod_mod]

/-- Membership in `zset`. -/
theorem mem_zset {g : Fin (q + 1)} {x : Fin q} {A B C : Fin (q + 1) → Fin q} :
    C ∈ zset L g x A B ↔ C ∈ L ∧ C g = x ∧ Touch C A ∧ Touch C B := by
  simp [zset]

/-- The circles through `(g, x)` that touch the circle `A`, not through `(g, x)`: `q` of them. -/
theorem card_touch_through_point (hL : IsOA 3 L) (hq : 2 ≤ q) {A : Fin (q + 1) → Fin q}
    (hA : A ∈ L) {g : Fin (q + 1)} {x : Fin q} (hAx : A g ≠ x) :
    (L.filter fun C => C g = x ∧ Touch C A).card = q := by
  refine Eq.trans ?_ (card_touch_through hL hq hA (l := g) (b := x) (Ne.symm hAx))
  congr 1
  exact filter_congr fun C _ => by rw [touch_comm]

/-- **Rule (3).** Let `A ≠ B` be circles through `(g, x')` and `x ≠ x'`. If `A`, `B` touch, no
circle through `(g, x)` touches both; otherwise exactly one does. -/
theorem rule3 (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)} {x x' : Fin q}
    (hxx : x ≠ x') {A B : Fin (q + 1) → Fin q} (hA : A ∈ L) (hB : B ∈ L) (hAg : A g = x')
    (hBg : B g = x') (hAB : A ≠ B) :
    (zset L g x A B).card = if agr A B = {g} then 0 else 1 := by
  set X := (L.filter fun B => B g = x').erase A with hX
  set TA := L.filter fun C => C g = x ∧ Touch C A with hTA
  have hTAc : TA.card = q := card_touch_through_point hL hq hA (hAg ▸ Ne.symm hxx)
  -- the sum of the counts
  have hsum : ∑ B ∈ X, (zset L g x A B).card = q * (q - 1) := by
    have : ∀ B, zset L g x A B = TA.filter fun C => Touch C B := fun B => by
      rw [zset, hTA, filter_filter]
      exact filter_congr fun C _ => by tauto
    simp_rw [this]
    rw [sum_card_filter_comm, sum_congr rfl (g := fun _ => q - 1), sum_const, hTAc, smul_eq_mul]
    intro C hC
    obtain ⟨hCL, hCx, hCA⟩ := mem_filter.1 hC
    have h1 := card_touch_through_point hL hq hCL (g := g) (x := x') (hCx ▸ hxx)
    have h2 : (L.filter fun B => B g = x' ∧ Touch B C) =
        insert A (X.filter fun B => Touch C B) := by
      ext B
      simp only [mem_filter, mem_insert, hX, mem_erase]
      constructor
      · rintro ⟨hBL, hBx, hBC⟩
        by_cases hBA : B = A
        · exact Or.inl hBA
        · exact Or.inr ⟨⟨hBA, hBL, hBx⟩, touch_comm.1 hBC⟩
      · rintro (rfl | ⟨⟨-, hBL, hBx⟩, hCB⟩)
        · exact ⟨hA, hAg, touch_comm.1 hCA⟩
        · exact ⟨hBL, hBx, touch_comm.1 hCB⟩
    rw [h2, card_insert_of_notMem (by simp [hX])] at h1
    omega
  -- the number of `B ∈ X` with a second common point
  have hcount : (X.filter fun B => ¬ agr A B = {g}).card = q * (q - 1) := by
    have hXc : X.card = q ^ 2 - 1 := by
      rw [hX, card_erase_of_mem (mem_filter.2 ⟨hA, hAg⟩), card_filter_one hL hq]
    have htouch : (X.filter fun B => agr A B = {g}).card = q - 1 := by
      rw [← card_touch_at hL hq hA g]
      congr 1
      ext B
      simp only [mem_filter, hX, mem_erase]
      constructor
      · rintro ⟨⟨-, hBL, -⟩, h⟩; exact ⟨hBL, h⟩
      · rintro ⟨hBL, h⟩
        refine ⟨⟨fun hBA => ?_, hBL, ?_⟩, h⟩
        · subst hBA; rw [agr_self] at h
          have := congrArg card h
          simp at this; omega
        · rw [← hAg]; exact ((agr_eq_singleton_iff.1 h).1).symm
    have := card_filter_add_card_filter_not (s := X) (fun B => agr A B = {g})
    rw [htouch, hXc] at this
    have hq2 : q * (q - 1) + q = q ^ 2 := by
      rw [Nat.mul_sub_one, sq]; have : q ≤ q * q := Nat.le_mul_self q; omega
    omega
  -- lower bound: every `B` with a second common point has an odd count
  have hlow : ∀ B ∈ X, (if ¬ agr A B = {g} then 1 else 0) ≤ (zset L g x A B).card := by
    intro B hB
    obtain ⟨hBA, hBL, hBx⟩ : B ≠ A ∧ B ∈ L ∧ B g = x' := by simpa [hX] using hB
    by_cases h : agr A B = {g}
    · simp [h]
    · rw [ite_eq_left h]
      have hg : g ∈ agr A B := mem_agr.2 (hAg.trans hBx.symm)
      have h2 := card_agr_le_two hL hA hBL (Ne.symm hBA)
      have h1 : ((agr A B).erase g).card = 1 := by
        rw [card_erase_of_mem hg]
        have : (agr A B).card ≠ 1 := fun h1 => h (by
          obtain ⟨m, hm⟩ := card_eq_one.1 h1
          rw [hm] at hg ⊢
          rw [mem_singleton.1 hg])
        have : 1 ≤ (agr A B).card := card_pos.2 ⟨g, hg⟩
        omega
      have := zset_card_mod_two hL hq hodd hA hBL (hAg ▸ Ne.symm hxx) (hBx ▸ Ne.symm hxx)
      rw [h1] at this
      omega
  have heq : ∑ B ∈ X, (if ¬ agr A B = {g} then 1 else 0) = ∑ B ∈ X, (zset L g x A B).card := by
    rw [hsum, ← hcount, card_filter]
  have hB : B ∈ X := by simp [hX, hB, hBg, Ne.symm hAB]
  have := (sum_eq_sum_iff_of_le hlow).1 heq B hB
  rw [← this]
  by_cases h : agr A B = {g} <;> simp [h]

/-- No circle through `(g, x)` touches two different circles that touch each other in `(g, x')`,
`x' ≠ x` (F2, uniqueness part, from rule (3)). -/
theorem not_touch_both (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)}
    {A B D : Fin (q + 1) → Fin q} (hA : A ∈ L) (hB : B ∈ L) (hD : D ∈ L) (hAB : A ≠ B)
    (hABg : agr A B = {g}) (hDg : D g ≠ A g) (hDA : Touch D A) (hDB : Touch D B) : False := by
  have hBg : B g = A g := ((agr_eq_singleton_iff.1 hABg).1).symm
  have := rule3 hL hq hodd hDg hA hB rfl hBg hAB
  rw [ite_eq_left hABg, card_eq_zero] at this
  have hmem : D ∈ zset L g (D g) A B := mem_zset.2 ⟨hD, rfl, hDA, hDB⟩
  rw [this] at hmem
  exact notMem_empty _ hmem

/-- **Rule (4).** Let `x, x', x''` be distinct, `A` a circle through `(g, x')` and `B` a circle
through `(g, x'')`. At most two circles through `(g, x)` touch both. -/
theorem rule4 (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)} {x x' x'' : Fin q}
    (h1 : x ≠ x') (h2 : x ≠ x'') (h3 : x' ≠ x'') {A B : Fin (q + 1) → Fin q} (hA : A ∈ L)
    (hAg : A g = x') (hB : B ∈ L) (hBg : B g = x'') : (zset L g x A B).card ≤ 2 := by
  set Y := L.filter fun B => B g = x'' with hY
  set TA := L.filter fun C => C g = x ∧ Touch C A with hTA
  have hTAc : TA.card = q := card_touch_through_point hL hq hA (hAg ▸ Ne.symm h1)
  have hzs : ∀ B, zset L g x A B = TA.filter fun C => Touch C B := fun B => by
    rw [zset, hTA, filter_filter]
    exact filter_congr fun C _ => by tauto
  have hTAmem : ∀ C ∈ TA, C ∈ L ∧ C g = x ∧ Touch C A := fun C hC => by
    simpa [hTA] using hC
  have hthrough : ∀ C ∈ TA, (Y.filter fun B => Touch C B).card = q := by
    intro C hC
    obtain ⟨hCL, hCx, -⟩ := hTAmem C hC
    refine Eq.trans ?_ (card_touch_through_point hL hq hCL (g := g) (x := x'') (hCx ▸ h2))
    rw [hY, filter_filter]
    congr 1
    exact filter_congr fun B _ => by rw [touch_comm]
  -- first moment
  have hS1 : ∑ B ∈ Y, (zset L g x A B).card = q * q := by
    simp_rw [hzs]
    rw [sum_card_filter_comm, sum_congr rfl hthrough, sum_const, hTAc, smul_eq_mul]
  -- second moment
  have hS2 : ∑ B ∈ Y, (zset L g x A B).card ^ 2 = q * q + q * (q - 1) := by
    have hsq : ∀ B, (zset L g x A B).card ^ 2 =
        ∑ C ∈ TA, ∑ C' ∈ TA, if Touch C B ∧ Touch C' B then 1 else 0 := fun B => by
      rw [hzs, sq, card_filter, sum_mul_sum]
      refine sum_congr rfl fun C _ => sum_congr rfl fun C' _ => ?_
      simp only [Touch]
      by_cases h : (agr C B).card = 1 <;> by_cases h' : (agr C' B).card = 1 <;> simp [h, h']
    simp_rw [hsq]
    rw [sum_comm, sum_congr rfl fun C _ => sum_comm]
    simp_rw [← card_filter]
    have hpair : ∀ C ∈ TA, ∀ C' ∈ TA, C ≠ C' →
        (Y.filter fun B => Touch C B ∧ Touch C' B).card = 1 := by
      intro C hC C' hC' hne
      obtain ⟨hCL, hCx, hCA⟩ := hTAmem C hC
      obtain ⟨hC'L, hC'x, hC'A⟩ := hTAmem C' hC'
      have hnt : agr C C' ≠ {g} := fun h =>
        not_touch_both hL hq hodd hCL hC'L hA hne h (by rw [hAg, hCx]; exact Ne.symm h1)
          (touch_comm.1 hCA) (touch_comm.1 hC'A)
      have := rule3 hL hq hodd (g := g) (x := x'') (x' := x) (Ne.symm h2) hCL hC'L hCx hC'x hne
      rw [ite_eq_right hnt] at this
      refine Eq.trans ?_ this
      rw [zset, hY, filter_filter]
      congr 1
      exact filter_congr fun B _ => by rw [touch_comm, @touch_comm _ _ B C']
    have hrow : ∀ C ∈ TA, ∑ C' ∈ TA, (Y.filter fun B => Touch C B ∧ Touch C' B).card =
        q + (q - 1) := by
      intro C hC
      rw [← add_sum_erase _ _ hC]
      congr 1
      · refine Eq.trans ?_ (hthrough C hC); congr 1; exact filter_congr fun B _ => and_self_iff
      · rw [sum_congr rfl fun C' hC' => hpair C hC C' (mem_of_mem_erase hC')
          (Ne.symm (ne_of_mem_erase hC')), sum_const, smul_eq_mul, mul_one,
          card_erase_of_mem hC, hTAc]
    rw [sum_congr rfl hrow, sum_const, hTAc, smul_eq_mul]
    ring
  -- number of odd counts
  have hodd_count : (Y.filter fun B => (zset L g x A B).card % 2 = 1).card = q := by
    refine Eq.trans ?_ (card_touch_through hL hq hA (l := g) (b := x'') (hAg ▸ Ne.symm h3))
    rw [hY, filter_filter]
    congr 1
    refine filter_congr fun B hBL => ?_
    constructor
    · rintro ⟨hBx, hodd'⟩
      refine ⟨hBx, ?_⟩
      have hm := zset_card_mod_two hL hq hodd hA hBL (hAg ▸ Ne.symm h1) (hBx ▸ Ne.symm h2)
      rw [agr_erase_of_ne (by rw [hAg, hBx]; exact h3)] at hm
      have hle := card_agr_le_two hL hA hBL (fun h => h3 (by rw [← hAg, ← hBx, h]))
      show (agr A B).card = 1
      omega
    · rintro ⟨hBx, hT⟩
      refine ⟨hBx, ?_⟩
      have hm := zset_card_mod_two hL hq hodd hA hBL (hAg ▸ Ne.symm h1) (hBx ▸ Ne.symm h2)
      rw [agr_erase_of_ne (by rw [hAg, hBx]; exact h3), hT] at hm
      exact hm
  -- conclusion: `Σ (z² + [z odd]) = 2 Σ z` with `2 z ≤ z² + [z odd]` pointwise
  have hle : ∀ B ∈ Y, 2 * (zset L g x A B).card ≤
      (zset L g x A B).card ^ 2 + (if (zset L g x A B).card % 2 = 1 then 1 else 0) := by
    intro B _
    generalize (zset L g x A B).card = z
    rcases Nat.lt_or_ge z 2 with h | h
    · interval_cases z <;> simp
    · have : 2 * z ≤ z ^ 2 := by nlinarith
      omega
  have heq : ∑ B ∈ Y, 2 * (zset L g x A B).card =
      ∑ B ∈ Y, ((zset L g x A B).card ^ 2 + if (zset L g x A B).card % 2 = 1 then 1 else 0) := by
    rw [← mul_sum, sum_add_distrib, ← card_filter, hS1, hS2, hodd_count]
    cases q with
    | zero => omega
    | succ n => simp [Nat.mul_succ]; ring
  have := (sum_eq_sum_iff_of_le hle).1 heq B (mem_filter.2 ⟨hB, hBg⟩)
  generalize (zset L g x A B).card = z at this
  by_contra hz
  have : 3 * z ≤ z ^ 2 := by nlinarith
  split_ifs at * <;> omega

/-- **F3.** Two different circles `E ≠ E'`, neither through `(g, a)`, have at most two common
touching circles through `(g, a)`. -/
theorem F3 (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) {g : Fin (q + 1)} {a : Fin q}
    {E E' : Fin (q + 1) → Fin q} (hE : E ∈ L) (hE' : E' ∈ L) (hEa : E g ≠ a) (hE'a : E' g ≠ a)
    (hne : E ≠ E') : (zset L g a E E').card ≤ 2 := by
  by_cases h : E g = E' g
  · have := rule3 hL hq hodd (Ne.symm hEa) hE hE' rfl h.symm hne
    split_ifs at this <;> omega
  · exact rule4 hL hq hodd (Ne.symm hEa) (Ne.symm hE'a) h hE rfl hE' rfl

end LaguerreArcs
