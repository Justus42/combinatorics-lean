/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import MdsQ9.Defs

/-!
# Basic facts on codes: puncturing, alphabet change, agreement, Hamming balls

* `isCode_puncture`, `exists_puncture`: deleting coordinates of an `(n, M, d)` code with `d ≥ 2`
  gives an `(n − 1, M, d − 1)` code (step R0 of the building plan).
* `isCode_transport`: a bijection of alphabets keeps the parameters.
* `restrict_injOn`: an `(n, 9^k, n − k + 1)` code is determined by any `k` coordinates (the
  direction MDS ⇒ orthogonal array of index one that the reductions need).
* `card_ball1`, `card_mul_le`, `exists_near`: Hamming balls of radius 1 over `Fin 9` have
  `1 + 8n` words; sphere packing; a code meeting the sphere packing bound with equality covers
  every word within distance 1.
-/

@[expose] public section

namespace MdsQ9

open Finset

/-! ### Hamming distance -/

/-- Splitting off coordinate `i`. -/
theorem hammingDist_succAbove {α : Type} [DecidableEq α] {n : ℕ} (x y : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    hammingDist x y =
      (if x i ≠ y i then 1 else 0) + hammingDist (x ∘ i.succAbove) (y ∘ i.succAbove) := by
  rw [hammingDist, hammingDist, card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  rfl

/-- Two words that agree on the coordinates `S` differ in at most `n − |S|` coordinates. -/
theorem hammingDist_le_of_agree {α : Type} [DecidableEq α] {n : ℕ} (x y : Fin n → α)
    (S : Finset (Fin n)) (h : ∀ j ∈ S, x j = y j) : hammingDist x y ≤ n - S.card := by
  have hsub : (univ.filter fun j => x j ≠ y j) ⊆ Sᶜ := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_compl]
    exact fun hS => hj (h j hS)
  calc hammingDist x y = (univ.filter fun j => x j ≠ y j).card := rfl
    _ ≤ Sᶜ.card := card_le_card hsub
    _ = n - S.card := by rw [card_compl, Fintype.card_fin]

/-! ### Puncturing -/

/-- Puncturing at coordinate `i`: an `(n + 1, M, d + 1)` code with `d ≥ 1` gives an `(n, M, d)`
code. -/
theorem isCode_puncture {α : Type} [DecidableEq α] {n M d : ℕ} {C : Finset (Fin (n + 1) → α)}
    (i : Fin (n + 1)) (hC : IsCode C M (d + 1)) (hd : 1 ≤ d) :
    IsCode (C.image fun w => w ∘ i.succAbove) M d := by
  obtain ⟨hcard, hdist⟩ := hC
  have key : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      d ≤ hammingDist (x ∘ i.succAbove) (y ∘ i.succAbove) := by
    intro x hx y hy hxy
    have h := hdist x hx y hy hxy
    rw [hammingDist_succAbove x y i] at h
    split_ifs at h <;> omega
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injOn, hcard]
    intro x hx y hy hxy
    by_contra hne
    have h := key x hx y hy hne
    have hxy' : x ∘ i.succAbove = y ∘ i.succAbove := hxy
    rw [hxy', hammingDist_self] at h
    omega
  · simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact key x hx y hy fun h => hne (h ▸ rfl)

/-- Puncturing `s` times: an `(n + s, M, d)` code with `d ≥ s + 1` gives an `(n, M, d − s)`
code. -/
theorem exists_puncture {α : Type} [DecidableEq α] {M : ℕ} :
    ∀ (s n d : ℕ) (C : Finset (Fin (n + s) → α)), IsCode C M d → s + 1 ≤ d →
      ∃ C' : Finset (Fin n → α), IsCode C' M (d - s)
  | 0, _, _, C, h, _ => ⟨C, by simpa using h⟩
  | s + 1, n, d, C, h, hd => by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have h1 := isCode_puncture (n := n + s) (C := C) (Fin.last _) h (by omega)
    obtain ⟨C', hC'⟩ := exists_puncture s n d' _ h1 (by omega)
    exact ⟨C', by rwa [show d' + 1 - (s + 1) = d' - s by omega]⟩

/-! ### Alphabet -/

/-- A bijection of alphabets keeps the parameters of a code. -/
theorem isCode_transport {α β : Type} [DecidableEq α] [DecidableEq β] {n M d : ℕ} (e : α ≃ β)
    {C : Finset (Fin n → α)} (h : IsCode C M d) : IsCode (C.image fun w => e ∘ w) M d := by
  obtain ⟨hcard, hdist⟩ := h
  have hd : ∀ x y : Fin n → α, hammingDist (e ∘ x) (e ∘ y) = hammingDist x y := fun x y =>
    hammingDist_comp (fun _ => e) (fun _ => e.injective)
  have hinj : Function.Injective fun w : Fin n → α => e ∘ w := fun x y hxy =>
    funext fun j => e.injective (congrFun hxy j)
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injective _ hinj, hcard]
  · simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [hd]
    exact hdist x hx y hy fun h => hne (h ▸ rfl)

/-! ### MDS codes are determined by any `k` coordinates -/

/-- In a code with minimum distance `n − k + 1`, two words that agree on `k` coordinates are
equal. -/
theorem eq_of_agree {α : Type} [DecidableEq α] {n M k : ℕ} {C : Finset (Fin n → α)}
    (hC : IsCode C M (n - k + 1)) (hk : k ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C) (h : ∀ j ∈ S, x j = y j) : x = y := by
  by_contra hne
  have h1 := hC.2 x hx y hy hne
  have h2 := hammingDist_le_of_agree x y S h
  omega

/-! ### Hamming balls of radius 1 over `Fin 9` -/

/-- The words within distance 1 of `c`. -/
def ball1 {n : ℕ} (c : Fin n → Fin 9) : Finset (Fin n → Fin 9) :=
  univ.filter fun x => hammingDist x c ≤ 1

theorem ball1_eq {n : ℕ} (c : Fin n → Fin 9) :
    ball1 c = insert c ((univ.sigma fun i : Fin n => univ.erase (c i)).image
      fun p => Function.update c p.1 p.2) := by
  ext x
  simp only [ball1, mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_sigma, mem_erase,
    ne_eq]
  constructor
  · intro hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with h0 | h1
    · exact Or.inl (hammingDist_eq_zero.1 h0)
    · right
      obtain ⟨i, hi⟩ := card_eq_one.1 h1
      have hxi : x i ≠ c i := by
        have : i ∈ univ.filter fun j => x j ≠ c j := by rw [hi]; exact mem_singleton_self i
        simpa using this
      refine ⟨⟨i, x i⟩, ⟨hxi, trivial⟩, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        by_contra hne
        have : j ∈ univ.filter fun j => x j ≠ c j := by simp [Ne.symm hne]
        rw [hi, mem_singleton] at this
        exact hj this
  · rintro (rfl | ⟨⟨i, a⟩, ⟨ha, -⟩, rfl⟩)
    · simp
    · have : (univ.filter fun j => Function.update c i a j ≠ c j) = {i} := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [ha]
        · simp [hj]
      show (univ.filter fun j => Function.update c i a j ≠ c j).card ≤ 1
      rw [this, card_singleton]

theorem card_ball1 {n : ℕ} (c : Fin n → Fin 9) : (ball1 c).card = 1 + 8 * n := by
  rw [ball1_eq, card_insert_of_notMem, card_image_of_injOn, card_sigma]
  · simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, sum_const,
      smul_eq_mul]
    omega
  · rintro ⟨i, a⟩ hia ⟨j, b⟩ hjb h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_erase,
      Set.mem_sdiff, Set.mem_singleton_iff, true_and] at hia hjb
    simp only at h
    by_cases hij : i = j
    · subst hij
      have := congrFun h i
      simp only [Function.update_self] at this
      subst this
      rfl
    · have := congrFun h i
      rw [Function.update_self, Function.update_of_ne hij] at this
      exact absurd this hia
  · simp only [mem_image, mem_sigma, mem_univ, mem_erase, ne_eq, true_and, not_exists, not_and]
    rintro ⟨i, a⟩ ha h
    have := congrFun h i
    rw [Function.update_self] at this
    exact ha.1 this

/-- The balls of radius 1 around the words of a code with minimum distance 3 are disjoint. -/
theorem pairwiseDisjoint_ball1 {n M : ℕ} {C : Finset (Fin n → Fin 9)} (h : IsCode C M 3) :
    (C : Set (Fin n → Fin 9)).PairwiseDisjoint ball1 := by
  intro c hc c' hc' hne
  rw [Function.onFun, disjoint_left]
  intro x hx hx'
  simp only [ball1, mem_filter, mem_univ, true_and] at hx hx'
  have h1 := h.2 c hc c' hc' hne
  have h2 := hammingDist_triangle c x c'
  rw [hammingDist_comm c x] at h2
  omega

/-- Sphere packing bound for radius 1 over `Fin 9`. -/
theorem card_mul_le {n M : ℕ} {C : Finset (Fin n → Fin 9)} (h : IsCode C M 3) :
    M * (1 + 8 * n) ≤ 9 ^ n := by
  have hu := card_biUnion (pairwiseDisjoint_ball1 h)
  simp only [card_ball1, sum_const, smul_eq_mul, h.1] at hu
  rw [← hu]
  calc (C.biUnion ball1).card ≤ (univ : Finset (Fin n → Fin 9)).card := card_le_univ _
    _ = 9 ^ n := by simp

/-- A code meeting the sphere packing bound with equality covers every word within
distance 1. -/
theorem exists_near {n M : ℕ} {C : Finset (Fin n → Fin 9)} (h : IsCode C M 3)
    (hM : M * (1 + 8 * n) = 9 ^ n) (x : Fin n → Fin 9) : ∃ c ∈ C, hammingDist x c ≤ 1 := by
  have hu := card_biUnion (pairwiseDisjoint_ball1 h)
  simp only [card_ball1, sum_const, smul_eq_mul, h.1] at hu
  have huniv : C.biUnion ball1 = univ := by
    apply eq_univ_of_card
    rw [hu, hM]
    simp
  have hx : x ∈ C.biUnion ball1 := by rw [huniv]; exact mem_univ x
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
  exact ⟨c, hc, by simpa [ball1] using hxc⟩

/-- If a code with minimum distance 3 has fewer than `9^n / (1 + 8n)` words, some word has
distance at least 2 from every code word. -/
theorem exists_far {n M : ℕ} {C : Finset (Fin n → Fin 9)} (h : IsCode C M 3)
    (hM : M * (1 + 8 * n) < 9 ^ n) : ∃ x : Fin n → Fin 9, ∀ c ∈ C, 2 ≤ hammingDist x c := by
  have hu := card_biUnion (pairwiseDisjoint_ball1 h)
  simp only [card_ball1, sum_const, smul_eq_mul, h.1] at hu
  have hlt : (C.biUnion ball1).card < (univ : Finset (Fin n → Fin 9)).card := by
    rw [hu]; simpa using hM
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, fun c hc => ?_⟩
  by_contra hlt2
  exact hx (mem_biUnion.2 ⟨c, hc, by simp only [ball1, mem_filter, mem_univ, true_and]; omega⟩)

end MdsQ9
