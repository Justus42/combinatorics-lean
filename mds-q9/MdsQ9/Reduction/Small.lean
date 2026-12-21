/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import MdsQ9.Reduction.Basic

/-!
# The hand cases `t = 2`, `t = 8` and `t ≥ 9` at length 11

* `no_code_t2` (T2, MOLS bound): there is no `(11, 9², 10)` code, i.e. no 9 MOLS of order 9.
  Fix a word `x`. For every coordinate `i` at least 8 other words agree with `x` in `i` (any two
  coordinates of the code take every pair of values exactly once); these sets are disjoint for
  different `i`, so `11 · 8 ≤ 81 − 1`, false.
* `no_code_t8` (T8, parity): there is no `(11, 9⁸, 4)` code. Puncturing at any coordinate gives a
  perfect `(10, 9⁸, 3)` code (`9⁸ · (1 + 8 · 10) = 9¹⁰`). A word `x` at distance at least 2 from
  the code exists (sphere packing at length 11). The code words at distance 2 from `x` then have
  pairwise disjoint supports of size 2 (minimum distance 4) that cover all 11 coordinates, so
  11 would be even.
* `no_code_large` (`t ≥ 9`, sphere packing): there is no `(k + 2, 9^k, 3)` code with `k ≥ 9`,
  since `1 + 8 (k + 2) > 81`.
-/

@[expose] public section

namespace MdsQ9

open Finset

/-! ### T2 -/

/-- In an `(n, 81, n − 1)` code over `Fin 9` with two different coordinates `i`, `j`, every pair
of symbols occurs at `(i, j)` in exactly one word. -/
theorem image_pair_eq_univ {n : ℕ} {C : Finset (Fin n → Fin 9)} (hC : IsCode C 81 (n - 1))
    (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    C.image (fun y => (y i, y j)) = univ := by
  have hinj : Set.InjOn (fun y : Fin n → Fin 9 => (y i, y j)) C := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    refine eq_of_agree (k := 2) (by simpa [show n - 2 + 1 = n - 1 by omega] using hC) hn {i, j}
      (card_pair hij) hx hy ?_
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · exact hxy.1
    · rw [mem_singleton.1 hl]; exact hxy.2
  apply eq_univ_of_card
  rw [card_image_of_injOn hinj, hC.1]
  simp

/-- **T2**: there is no `(11, 9², 10)` code over `Fin 9` (no 9 MOLS of order 9). -/
theorem no_code_t2 (C : Finset (Fin 11 → Fin 9)) : ¬ IsCode C (9 ^ 2) (11 - 2 + 1) := by
  intro hC
  have hC' : IsCode C 81 10 := hC
  obtain ⟨x, hx⟩ : C.Nonempty := by rw [← card_pos, hC'.1]; norm_num
  -- the words `≠ x` that agree with `x` in coordinate `i`
  let A : Fin 11 → Finset (Fin 11 → Fin 9) := fun i => C.filter fun y => y ≠ x ∧ y i = x i
  have hA : ∀ i, 8 ≤ (A i).card := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 11, i ≠ j := ⟨if i = 0 then 1 else 0, by split_ifs <;> simp_all⟩
    have himg := image_pair_eq_univ (n := 11) hC' (by norm_num) hij
    have hsub : ({x i} ×ˢ (univ.erase (x j)) : Finset (Fin 9 × Fin 9)) ⊆
        (A i).image fun y => (y i, y j) := by
      rintro ⟨a, b⟩ hab
      simp only [mem_product, mem_singleton, mem_erase, mem_univ, and_true] at hab
      have : (a, b) ∈ C.image fun y => (y i, y j) := by rw [himg]; exact mem_univ _
      obtain ⟨y, hy, hyab⟩ := mem_image.1 this
      simp only [Prod.mk.injEq] at hyab
      refine mem_image.2 ⟨y, ?_, by rw [hyab.1, hyab.2]⟩
      simp only [A, mem_filter]
      refine ⟨hy, fun hyx => hab.2 ?_, by rw [hyab.1, hab.1]⟩
      rw [← hyab.2, hyx]
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := A i) (f := fun y => (y i, y j))
    simp only [card_product, card_singleton, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at h1
    omega
  have hdisj : ((univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint A := by
    intro i _ i' _ hii'
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    simp only [A, mem_filter] at hy hy'
    have := eq_of_agree (k := 2) (n := 11) (by simpa using hC') (by norm_num) {i, i'}
      (card_pair hii') hy.1 hx (by
        intro l hl
        rcases mem_insert.1 hl with rfl | hl
        · exact hy.2.2
        · rw [mem_singleton.1 hl]; exact hy'.2.2)
    exact hy.2.1 this
  have hsub : (univ : Finset (Fin 11)).biUnion A ⊆ C.erase x := by
    intro y hy
    obtain ⟨i, -, hyi⟩ := mem_biUnion.1 hy
    simp only [A, mem_filter] at hyi
    exact mem_erase.2 ⟨hyi.2.1, hyi.1⟩
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj, card_erase_of_mem hx, hC'.1] at h1
  have h2 : ∑ i : Fin 11, 8 ≤ ∑ i : Fin 11, (A i).card := sum_le_sum fun i _ => hA i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-! ### T8 -/

/-- **T8**: there is no `(11, 9⁸, 4)` code over `Fin 9`. -/
theorem no_code_t8 (C : Finset (Fin 11 → Fin 9)) : ¬ IsCode C (9 ^ 8) (11 - 8 + 1) := by
  intro hC
  have hC4 : IsCode C (9 ^ 8) 4 := hC
  have hC3 : IsCode C (9 ^ 8) 3 := ⟨hC4.1, fun x hx y hy h => le_trans (by norm_num) (hC4.2 x hx y hy h)⟩
  obtain ⟨x, hx⟩ := exists_far hC3 (by norm_num)
  -- every coordinate lies in the support of `x − c` for a code word `c` at distance 2
  have hcov : ∀ i : Fin 11, ∃ c ∈ C, hammingDist x c = 2 ∧ x i ≠ c i := by
    intro i
    have hP := isCode_puncture (n := 10) (d := 3) i hC4 (by norm_num)
    obtain ⟨c', hc', hxc'⟩ := exists_near hP (by norm_num) (x ∘ i.succAbove)
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    refine ⟨c, hc, ?_⟩
    have h2 := hx c hc
    have hsplit := hammingDist_succAbove x c i
    split_ifs at hsplit with hxi
    · exact ⟨by simp only [Function.comp_def] at hxc' hsplit; omega, hxi⟩
    · simp only [Function.comp_def] at hxc' hsplit; omega
  let S := C.filter fun c => hammingDist x c = 2
  let D : (Fin 11 → Fin 9) → Finset (Fin 11) := fun c => univ.filter fun j => x j ≠ c j
  have hD : ∀ c ∈ S, (D c).card = 2 := fun c hc => (mem_filter.1 hc).2
  have hunion : S.biUnion D = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨c, hc, h2, hi⟩ := hcov i
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨hc, h2⟩, by simp [D, hi]⟩
  have hdisj : (S : Set (Fin 11 → Fin 9)).PairwiseDisjoint D := by
    intro c hc c' hc' hne
    have hc1 := (mem_filter.1 hc).1
    have hc1' := (mem_filter.1 hc').1
    have h4 := hC4.2 c hc1 c' hc1' hne
    have hsub : (univ.filter fun j => c j ≠ c' j) ⊆ D c ∪ D c' := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [D, mem_union, mem_filter, mem_univ, true_and]
      by_contra h
      simp only [not_or, not_not] at h
      exact hj (h.1.symm.trans h.2)
    have h5 : 4 ≤ (D c ∪ D c').card := le_trans h4 (card_le_card hsub)
    have h6 := card_union_add_card_inter (D c) (D c')
    rw [hD c hc, hD c' hc'] at h6
    have h7 : (D c ∩ D c').card = 0 := by omega
    rw [Function.onFun, disjoint_iff_inter_eq_empty, ← card_eq_zero]
    exact h7
  have hcard := card_biUnion hdisj
  rw [hunion, sum_congr rfl hD] at hcard
  simp only [card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at hcard
  omega

/-! ### `t ≥ 9` -/

/-- **`t ≥ 9`**: there is no `(k + 2, 9^k, 3)` code over `Fin 9` with `k ≥ 9`. -/
theorem no_code_large (k : ℕ) (hk : 9 ≤ k) (C : Finset (Fin (k + 2) → Fin 9)) :
    ¬ IsCode C (9 ^ k) 3 := by
  intro hC
  have h := card_mul_le hC
  rw [pow_add] at h
  have h9 : 0 < 9 ^ k := by positivity
  have : 1 + 8 * (k + 2) ≤ 9 ^ 2 := le_of_mul_le_mul_left h h9
  omega

end MdsQ9
