/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.ArcT

/-!
# Moments of `k` and `t` (steps 1, 2, 4; Dot 3)

Let `K` be a `(q + 1)`-arc, `P = (g, K g)`, `𝓔 = offP L g K` the circles not through `P`,
`T = tangents L g (K g) K`, and for `E ∈ 𝓔`

* `kk g K E`: the number of common points of `E` and `K` (all off `g`),
* `tt L g K E`: the number of circles of `T` touching `E`.

`sum_choose_card_filter` is the binomial moment identity
`Σ_e C(|{x ∈ A : R x e}|, r) = Σ_{S ⊆ A, |S| = r} |{e : R x e for all x ∈ S}|`.

* Step 1 (`sum_kk`, `sum_choose_two_kk`, `sum_choose_three_kk`): `Σ k = q · q (q − 1)`,
  `Σ C(k, 2) = C(q, 2) (q − 1)` (for any word `K`), `Σ C(k, 3) = C(q, 3)` (for an arc).
* Step 2 (`sum_tt_le`, `le_sum_choose_two_tt`, `sum_choose_three_tt_le`): `Σ t ≤ q · q (q − 1)`
  (V(a)), `C(q, 2) (q − 1) ≤ Σ C(t, 2)` (V(b), T(b)), `Σ C(t, 3) ≤ C(q, 3)` (F3).
* Step 4 (`sum_tt_mul_kk_le`): `Σ t k ≤ q · q (q − 1)` (V(d)).
-/

@[expose] public section

namespace LaguerreArcs

open Finset

/-- **Binomial moment identity.** -/
theorem sum_choose_card_filter {α β : Type*} (A : Finset α) (F : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] (r : ℕ) :
    ∑ e ∈ F, (A.filter fun x => R x e).card.choose r =
      ∑ S ∈ A.powersetCard r, (F.filter fun e => ∀ x ∈ S, R x e).card := by
  have h : ∀ e, (A.filter fun x => R x e).card.choose r =
      ((A.powersetCard r).filter fun S => ∀ x ∈ S, R x e).card := by
    intro e
    rw [← card_powersetCard]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨⟨fun x hx => (h hx).1, hc⟩, fun x hx => (h hx).2⟩
    · rintro ⟨⟨h, hc⟩, h'⟩
      exact ⟨fun x hx => ⟨h hx, h' x hx⟩, hc⟩
  simp_rw [h]
  exact sum_card_filter_comm F (A.powersetCard r) fun e S => ∀ x ∈ S, R x e

theorem mul_pred_add (q : ℕ) (hq : 1 ≤ q) : q * (q - 1) + q = q ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

variable {q : ℕ} {L : Finset (Fin (q + 1) → Fin q)}

/-- The circles not through `(g, K g)`. -/
def offP (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (K : Fin (q + 1) → Fin q) :
    Finset (Fin (q + 1) → Fin q) :=
  L.filter fun E => E g ≠ K g

/-- `k(E)`: the number of common points of `E` and `K` off `g`. -/
def kk (g : Fin (q + 1)) (K E : Fin (q + 1) → Fin q) : ℕ :=
  ((univ.erase g).filter fun j => E j = K j).card

/-- `t(E)`: the number of tangents of `K` at `(g, K g)` touching `E`. -/
def tt (L : Finset (Fin (q + 1) → Fin q)) (g : Fin (q + 1)) (K E : Fin (q + 1) → Fin q) : ℕ :=
  ((tangents L g (K g) K).filter fun C => Touch C E).card

theorem card_powersetCard_erase (g : Fin (q + 1)) (r : ℕ) :
    ((univ.erase g).powersetCard r).card = q.choose r := by
  rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- Circles not through `(g, K g)` agreeing with `K` on `S` (columns `≠ g`), and circles agreeing
with `K` on `S` and in `g`: together `q ^ (3 − |S|)`. -/
theorem card_off_pattern (hL : IsOA 3 L) (hq : 2 ≤ q) (K : Fin (q + 1) → Fin q) (g : Fin (q + 1))
    (S : Finset (Fin (q + 1))) (hSc : S.card ≤ 3) :
    ((offP L g K).filter fun E => ∀ j ∈ S, E j = K j).card +
      (L.filter fun E => ∀ j ∈ insert g S, E j = K j).card = q ^ (3 - S.card) := by
  have h1 : ((offP L g K).filter fun E => ∀ j ∈ S, E j = K j) =
      (L.filter fun E => ∀ j ∈ S, E j = K j).filter fun E => ¬ E g = K g := by
    simp only [offP, filter_filter]
    exact filter_congr fun E _ => and_comm
  have h2 : (L.filter fun E => ∀ j ∈ insert g S, E j = K j) =
      (L.filter fun E => ∀ j ∈ S, E j = K j).filter fun E => E g = K g := by
    simp only [filter_filter, forall_mem_insert]
    exact filter_congr fun E _ => and_comm
  rw [h1, h2, ← card_pattern hL hq K S hSc]
  have := card_filter_add_card_filter_not (s := L.filter fun E => ∀ j ∈ S, E j = K j)
    (p := fun E => E g = K g)
  omega

section Arc

variable {K : Fin (q + 1) → Fin q}

theorem sum_kk_choose_eq (g : Fin (q + 1)) (r c : ℕ) (hc : ∀ S ∈ (univ.erase g).powersetCard r,
      ((offP L g K).filter fun E => ∀ j ∈ S, E j = K j).card = c) :
    ∑ E ∈ offP L g K, (kk g K E).choose r = q.choose r * c := by
  calc ∑ E ∈ offP L g K, (kk g K E).choose r
      = ∑ S ∈ (univ.erase g).powersetCard r,
        ((offP L g K).filter fun E => ∀ j ∈ S, E j = K j).card := by
        convert sum_choose_card_filter (univ.erase g) (offP L g K) (fun j E => E j = K j) r
          using 3 <;> first | rfl | (ext; simp)
    _ = ∑ S ∈ (univ.erase g).powersetCard r, c := sum_congr rfl hc
    _ = q.choose r * c := by rw [sum_const, smul_eq_mul, card_powersetCard_erase]

theorem mem_powersetCard_erase {g : Fin (q + 1)} {r : ℕ} {S : Finset (Fin (q + 1))}
    (hS : S ∈ (univ.erase g).powersetCard r) : g ∉ S ∧ S.card = r := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
  exact ⟨fun h => (mem_erase.1 (h1 h)).1 rfl, h2⟩

/-- **Step 1**, first moment. -/
theorem sum_kk (hL : IsOA 3 L) (hq : 2 ≤ q) (g : Fin (q + 1)) :
    ∑ E ∈ offP L g K, kk g K E = q * (q * (q - 1)) := by
  have key := sum_kk_choose_eq (L := L) (K := K) g 1 (q * (q - 1)) fun S hS => by
    obtain ⟨hgS, hSc⟩ := mem_powersetCard_erase hS
    have h := card_off_pattern hL hq K g S (by omega)
    rw [card_pattern hL hq K _ (by rw [card_insert_of_notMem hgS]; omega),
      card_insert_of_notMem hgS, hSc] at h
    have := mul_pred_add q (by omega)
    simp only [show 3 - (1 + 1) = 1 by rfl, show 3 - 1 = 2 by rfl, pow_one] at h
    omega
  simpa only [Nat.choose_one_right] using key

/-- **Step 1**, second moment. -/
theorem sum_choose_two_kk (hL : IsOA 3 L) (hq : 2 ≤ q) (g : Fin (q + 1)) :
    ∑ E ∈ offP L g K, (kk g K E).choose 2 = q.choose 2 * (q - 1) := by
  refine sum_kk_choose_eq g 2 _ fun S hS => ?_
  obtain ⟨hgS, hSc⟩ := mem_powersetCard_erase hS
  have h := card_off_pattern hL hq K g S (by omega)
  rw [card_pattern hL hq K _ (by rw [card_insert_of_notMem hgS]; omega),
    card_insert_of_notMem hgS, hSc] at h
  simp only [show 3 - (2 + 1) = 0 by rfl, show 3 - 2 = 1 by rfl, pow_one, pow_zero] at h
  omega

/-- **Step 1**, third moment. -/
theorem sum_choose_three_kk (hL : IsOA 3 L) (hq : 2 ≤ q) (hK : IsArc L K) (g : Fin (q + 1)) :
    ∑ E ∈ offP L g K, (kk g K E).choose 3 = q.choose 3 := by
  rw [← mul_one (q.choose 3)]
  refine sum_kk_choose_eq g 3 _ fun S hS => ?_
  obtain ⟨hgS, hSc⟩ := mem_powersetCard_erase hS
  have h := card_off_pattern hL hq K g S (by omega)
  have h0 : (L.filter fun E => ∀ j ∈ insert g S, E j = K j).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hpat
    have h4 : (insert g S).card ≤ (agr w K).card :=
      card_le_card fun j hj => mem_agr.2 (hpat j hj)
    rw [card_insert_of_notMem hgS, hSc] at h4
    have := card_agr_le_three hK hw
    omega
  rw [h0, hSc] at h
  simpa using h

/-- **Step 2**, first moment (V(a)). -/
theorem sum_tt_le (hL : IsOA 3 L) (hq : 2 ≤ q) (hK : IsArc L K) (g : Fin (q + 1)) :
    ∑ E ∈ offP L g K, tt L g K E ≤ q * (q * (q - 1)) := by
  have hX := isOvalAt_arc hL hq hK g
  calc ∑ E ∈ offP L g K, tt L g K E
      = ∑ C ∈ tangents L g (K g) K, ((offP L g K).filter fun E => Touch C E).card :=
        sum_card_filter_comm _ _ _
    _ ≤ ∑ C ∈ tangents L g (K g) K, q * (q - 1) := sum_le_sum fun C hC => by
        obtain ⟨hCL, hCg, -⟩ := mem_tangents.1 hC
        exact card_touch_off_le hL hq hCL hCg
    _ = q * (q * (q - 1)) := by rw [sum_const, hX.card_tangents, smul_eq_mul]

/-- **Step 2**, second moment (V(b) with T(b)). -/
theorem le_sum_choose_two_tt (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) (hK : IsArc L K)
    (g : Fin (q + 1)) :
    q.choose 2 * (q - 1) ≤ ∑ E ∈ offP L g K, (tt L g K E).choose 2 := by
  have hX := isOvalAt_arc hL hq hK g
  calc q.choose 2 * (q - 1)
      = ∑ S ∈ (tangents L g (K g) K).powersetCard 2, (q - 1) := by
        rw [sum_const, card_powersetCard, hX.card_tangents, smul_eq_mul]
    _ ≤ ∑ S ∈ (tangents L g (K g) K).powersetCard 2,
        ((offP L g K).filter fun E => ∀ C ∈ S, Touch C E).card := sum_le_sum fun S hS => by
        obtain ⟨hST, hSc⟩ := mem_powersetCard.1 hS
        obtain ⟨C, C', hne, rfl⟩ := card_eq_two.1 hSc
        have hC := hST (mem_insert_self C {C'})
        have hC' := hST (mem_insert_of_mem (mem_singleton_self C'))
        obtain ⟨hCL, hCg, -⟩ := mem_tangents.1 hC
        obtain ⟨hC'L, hC'g, -⟩ := mem_tangents.1 hC'
        refine (le_card_common_touch hL hq hodd hCL hCg hC'L hC'g hne
          (hX.tangent_pair hL hq hodd hC hC' hne)).trans (le_of_eq ?_)
        simp only [offP]
        congr 1
        exact filter_congr fun E _ => by simp
    _ = ∑ E ∈ offP L g K, (tt L g K E).choose 2 := by
        convert (sum_choose_card_filter (tangents L g (K g) K) (offP L g K)
          (fun C E => Touch C E) 2).symm using 3 <;> first | rfl | (ext; simp)

/-- **Step 2**, third moment (F3). -/
theorem sum_choose_three_tt_le (hL : IsOA 3 L) (hq : 2 ≤ q) (hodd : Odd q) (hK : IsArc L K)
    (g : Fin (q + 1)) : ∑ E ∈ offP L g K, (tt L g K E).choose 3 ≤ q.choose 3 := by
  have hX := isOvalAt_arc hL hq hK g
  calc ∑ E ∈ offP L g K, (tt L g K E).choose 3
      = ∑ S ∈ (tangents L g (K g) K).powersetCard 3,
        ((offP L g K).filter fun E => ∀ C ∈ S, Touch C E).card  := by
        convert sum_choose_card_filter (tangents L g (K g) K) (offP L g K) (fun C E => Touch C E) 3
          using 3 <;> first | rfl | (ext; simp)
    _ ≤ ∑ S ∈ (tangents L g (K g) K).powersetCard 3, 1 := sum_le_sum fun S hS => by
        obtain ⟨hST, hSc⟩ := mem_powersetCard.1 hS
        exact card_triple_touch_le hL hq hodd hSc fun C hC => by
          obtain ⟨hCL, hCg, -⟩ := mem_tangents.1 (hST hC)
          exact ⟨hCL, hCg⟩
    _ = q.choose 3 := by rw [sum_const, card_powersetCard, hX.card_tangents, smul_eq_mul, mul_one]

/-- **Step 4** (V(d)). -/
theorem sum_tt_mul_kk_le (hL : IsOA 3 L) (hq : 2 ≤ q) (hK : IsArc L K) (g : Fin (q + 1)) :
    ∑ E ∈ offP L g K, tt L g K E * kk g K E ≤ q * (q * (q - 1)) := by
  have hX := isOvalAt_arc hL hq hK g
  have h : ∀ E, tt L g K E * kk g K E =
      ((tangents L g (K g) K ×ˢ univ.erase g).filter fun p => Touch p.1 E ∧ E p.2 = K p.2).card := by
    intro E
    rw [filter_product (p := fun C => Touch C E) (q := fun j => E j = K j), card_product]
    rfl
  simp_rw [h]
  have hc : (tangents L g (K g) K ×ˢ univ.erase g).card = q * q := by
    rw [card_product, hX.card_tangents, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  calc ∑ E ∈ offP L g K,
        ((tangents L g (K g) K ×ˢ univ.erase g).filter fun p => Touch p.1 E ∧ E p.2 = K p.2).card
      = ∑ p ∈ tangents L g (K g) K ×ˢ univ.erase g,
        ((offP L g K).filter fun E => Touch p.1 E ∧ E p.2 = K p.2).card :=
        sum_card_filter_comm _ _ _
    _ ≤ ∑ p ∈ tangents L g (K g) K ×ˢ univ.erase g, (q - 1) := sum_le_sum fun p hp => by
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        obtain ⟨hCL, hCg, -⟩ := mem_tangents.1 hp1
        exact card_touch_through_off_le hL hq hCL hCg (ne_of_mem_erase hp2) (K p.2)
    _ = q * (q * (q - 1)) := by rw [sum_const, hc, smul_eq_mul, mul_assoc]

end Arc

end LaguerreArcs
