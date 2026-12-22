/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Cover
public import MdsQ9.Chain.T4

/-!
# The layer step for any length (stage 3 part 2)

Generic versions of the pieces of `T4.lean` (there for length 10), for codes `Y` of length
`n + 1` with `9^(t+1)` words and minimum distance `n − t + 1`:

* `layer c Y`: the words with last symbol `c`, last coordinate deleted; a code with `9^t` words
  and the same minimum distance (`isCode_layer`; `layer 0 = shorten`);
* `prefN Y`: the prefixes of the words with last symbol `≠ 0` (`card_prefN`, `prefN_sub`);
* the orthogonal-array property (`exists_of_OA`, `exists_hit`): an MDS code with `9^k` words
  has, for any `k` coordinates and any values there, a word taking these values;
* the color map read off a partition of the vertices into 8 listed sets (`exists_rho`), the
  symbol permutation `τ` (`exists_tau`);
* code equivalence: composition and inversion of `equivMap`, `extMap` as an `equivMap`
  (`codeEquiv_of_image`).
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### Layers and prefixes -/

/-- Layer `c`: the words with last symbol `c`, last coordinate deleted. -/
def layer {n : ℕ} (c : Fin 9) (Y : Finset (Fin (n + 1) → Fin 9)) : Finset (Fin n → Fin 9) :=
  (Y.filter fun w => w (Fin.last n) = c).image initW

theorem mem_layer {n : ℕ} {c : Fin 9} {Y : Finset (Fin (n + 1) → Fin 9)} {u : Fin n → Fin 9} :
    u ∈ layer c Y ↔ snocW u c ∈ Y := by
  unfold layer
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, h0⟩, rfl⟩; rwa [← h0, snocW_initW]
  · intro h; exact ⟨_, ⟨h, snocW_last u c⟩, initW_snocW u c⟩

theorem layer_zero {n : ℕ} (Y : Finset (Fin (n + 1) → Fin 9)) : layer 0 Y = shorten Y := rfl

/-- Two words of a code with distance `≥ 2` and the same first `n` coordinates are equal. -/
theorem eq_of_initW {n M d : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)} (hY : IsCode Y M d)
    (hd : 2 ≤ d) {x y : Fin (n + 1) → Fin 9} (hx : x ∈ Y) (hy : y ∈ Y) (h : initW x = initW y) :
    x = y := by
  by_contra hne
  have h1 := hY.2 x hx y hy hne
  rw [hammingDist_last, h, hammingDist_self] at h1
  split_ifs at h1 <;> omega

theorem isCode_layer {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) (ht : t ≤ n) (c : Fin 9) :
    IsCode (layer c Y) (9 ^ t) (n - t + 1) := by
  have key : ∀ x ∈ Y.filter (fun w => w (Fin.last n) = c), ∀ y ∈ Y.filter (fun w => w (Fin.last n) = c),
      hammingDist (initW x) (initW y) = hammingDist x y := by
    intro x hx y hy
    simp only [mem_filter] at hx hy
    rw [hammingDist_last x y, hx.2, hy.2]; simp
  refine ⟨?_, ?_⟩
  · unfold layer
    rw [card_image_of_injOn, card_layer hY ht]
    intro x hx y hy hxy
    by_contra hne
    have h1 := hY.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    rw [← key x hx y hy, show initW x = initW y from hxy, hammingDist_self] at h1
    omega
  · unfold layer
    simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [key x hx y hy]
    exact hY.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 fun h => hne (h ▸ rfl)

/-- The prefixes of the words with last symbol `≠ 0`. -/
def prefN {n : ℕ} (Y : Finset (Fin (n + 1) → Fin 9)) : Finset (Fin n → Fin 9) :=
  (Y.filter fun w => w (Fin.last n) ≠ 0).image initW

theorem mem_prefN {n : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)} {u : Fin n → Fin 9} :
    u ∈ prefN Y ↔ ∃ w ∈ Y, w (Fin.last n) ≠ 0 ∧ initW w = u := by
  unfold prefN
  simp only [mem_image, mem_filter, and_assoc]

theorem card_prefN {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) (ht : t < n) :
    (prefN Y).card = 9 ^ (t + 1) - 9 ^ t := by
  have h0 := card_layer hY ht.le 0
  have hsum := card_filter_add_card_filter_not (s := Y) (fun w => w (Fin.last n) = 0)
  rw [h0, hY.1] at hsum
  unfold prefN
  rw [card_image_of_injOn]
  · simp only [ne_eq]; omega
  intro x hx y hy hxy
  exact eq_of_initW hY (by omega) (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy

/-- The prefixes are candidates: agreement at most `t` with every word of the shortening. -/
theorem prefN_far {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R : List ℕ} (hsh : shorten Y = ofList n R)
    {u : Fin n → Fin 9} (hu : u ∈ prefN Y) : ∀ a ∈ R, n - t ≤ hammingDist u (dec n a) := by
  intro a ha
  obtain ⟨w, hw, hl, rfl⟩ := mem_prefN.mp hu
  exact far_of_layer hY hw hl (dec n a) (by rw [hsh]; exact mem_ofList.mpr ⟨a, ha, rfl⟩)

/-! ### Orthogonal arrays -/

/-- **OA property**: an MDS code with `9^k` words takes any values on any `k` coordinates. -/
theorem exists_of_OA {n k : ℕ} {C : Finset (Fin n → Fin 9)} (hC : IsCode C (9 ^ k) (n - k + 1))
    (hk : k ≤ n) (S : Finset (Fin n)) (hS : S.card = k) (x : Fin n → Fin 9) :
    ∃ w ∈ C, ∀ j ∈ S, w j = x j := by
  let proj : (Fin n → Fin 9) → (S → Fin 9) := fun w j => w j
  have hinj : Set.InjOn proj C := fun a ha b hb hab =>
    eq_of_agree hC hk S hS ha hb fun j hj => congrFun hab ⟨j, hj⟩
  have hcard : (univ : Finset (S → Fin 9)).card ≤ (C.image proj).card := by
    rw [card_image_of_injOn hinj, hC.1, card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hS]
  have huniv := eq_of_subset_of_card_le (subset_univ _) hcard
  have hx : (fun j : S => x j) ∈ C.image proj := huniv ▸ mem_univ _
  obtain ⟨w, hw, he⟩ := mem_image.mp hx
  exact ⟨w, hw, fun j hj => congrFun he ⟨j, hj⟩⟩

/-- The value of the pattern `P` at column `j` (`0` if `j` is not a column of `P`). -/
def patVal : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: P, j => if p.1 = j then p.2 else patVal P j

theorem patVal_of_mem {P : List (ℕ × ℕ)} (hP : (P.map Prod.fst).Nodup) {p : ℕ × ℕ} (hp : p ∈ P) :
    patVal P p.1 = p.2 := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hP
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [patVal]
    · have hne : q.1 ≠ p.1 := fun h => hP.1 ⟨p, hp, h.symm⟩
      simp only [patVal, hne, ite_false]
      exact ih hP.2 hp

/-- An MDS code with `9^k` words hits every pattern of length `k`. -/
theorem exists_hit {n k : ℕ} {C : Finset (Fin n → Fin 9)} (hC : IsCode C (9 ^ k) (n - k + 1))
    (hk : k ≤ n) {P : List (ℕ × ℕ)} (hP : patOk n k P = true) :
    ∃ w ∈ C, ∀ p ∈ P, ∃ h : p.1 < n, (w ⟨p.1, h⟩ : ℕ) = p.2 := by
  simp only [patOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP
  obtain ⟨⟨hl, hnd⟩, hlt⟩ := hP
  let S : Finset (Fin n) := univ.filter fun j => (j : ℕ) ∈ P.map Prod.fst
  have hS : S.card = k := by
    have : S.map Fin.valEmbedding = (P.map Prod.fst).toFinset := by
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
        List.mem_toFinset, S]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        exact ⟨⟨p.1, (hlt p hp).1⟩, by simpa using hi, rfl⟩
    rw [← card_map Fin.valEmbedding, this, List.toFinset_card_of_nodup hnd, List.length_map, hl]
  obtain ⟨w, hw, hx⟩ := exists_of_OA hC hk S hS fun j => ⟨patVal P j % 9, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨w, hw, fun p hp => ⟨(hlt p hp).1, ?_⟩⟩
  have hj : (⟨p.1, (hlt p hp).1⟩ : Fin n) ∈ S := by
    simp only [mem_filter, mem_univ, true_and, S]
    exact List.mem_map_of_mem hp
  rw [hx _ hj]
  simp only
  rw [patVal_of_mem hnd hp, Nat.mod_eq_of_lt (hlt p hp).2]

/-! ### Word lists without repetition -/

theorem dgt9_zero_of_lt {e : ℕ} : ∀ {n : ℕ}, e < 9 ^ n → ∀ j, n ≤ j → dgt9 e j = 0 := by
  intro n he j hj
  unfold dgt9
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hj))]

theorem eq_of_dec_eq {n a b : ℕ} (ha : a < 9 ^ n) (hb : b < 9 ^ n) (h : dec n a = dec n b) :
    a = b := by
  have hd : ∀ j, dgt9 a j = dgt9 b j := by
    intro j
    by_cases hj : j < n
    · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
    · rw [dgt9_zero_of_lt ha j (by omega), dgt9_zero_of_lt hb j (by omega)]
  have key : ∀ m x y : ℕ, (∀ j, dgt9 x j = dgt9 y j) → x < 9 ^ m → y < 9 ^ m → x = y := by
    intro m
    induction m with
    | zero => intro x y _ hx hy; simp at hx hy; omega
    | succ m ih =>
      intro x y hxy hx hy
      have h0 := hxy 0
      simp only [dgt9, pow_zero, Nat.div_one] at h0
      have hs : ∀ j, dgt9 (x / 9) j = dgt9 (y / 9) j := by
        intro j
        have := hxy (j + 1)
        unfold dgt9 at this ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
      have := ih _ _ hs (by rw [pow_succ] at hx; omega) (by rw [pow_succ] at hy; omega)
      omega
  exact key n a b hd ha hb

/-- The list is strictly increasing in the key `κ`. -/
def ascB (κ : ℕ → ℕ) : List ℕ → Bool
  | a :: b :: L => decide (κ a < κ b) && ascB κ (b :: L)
  | _ => true

theorem ascB_lt (κ : ℕ → ℕ) :
    ∀ (L : List ℕ) (a : ℕ), ascB κ (a :: L) = true → ∀ b ∈ L, κ a < κ b := by
  intro L
  induction L with
  | nil => intro a _ b hb; simp at hb
  | cons c L ih =>
    intro a h b hb
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact h.1.trans (ih c h.2 b hb)

/-- A list strictly increasing in a key has no repeated entries. -/
theorem nodup_of_ascB (κ : ℕ → ℕ) : ∀ {L : List ℕ}, ascB κ L = true → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a L ih =>
    intro h
    refine List.nodup_cons.mpr ⟨fun ha => lt_irrefl _ (ascB_lt κ L a h a ha), ih ?_⟩
    cases L with
    | nil => rfl
    | cons b L => simp only [ascB, Bool.and_eq_true] at h; exact h.2

/-- The key ordering the candidate lists: bucket `e % 81` first. -/
def bkey (e : ℕ) : ℕ := e % 81 * 9 ^ 10 + e

theorem dec_injOn {n : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n) {u v : ℕ}
    (hu : u < L.length) (hv : v < L.length) (h : dec n (L.getD u 0) = dec n (L.getD v 0)) :
    u = v := by
  rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h
  have := eq_of_dec_eq (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _)) h
  exact (List.Nodup.getElem_inj_iff hnd).mp this

theorem card_ofList {n : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n) :
    (ofList n L).card = L.length := by
  unfold ofList
  rw [List.toFinset_card_of_nodup, List.length_map]
  refine List.Nodup.map_on (fun a ha b hb h => eq_of_dec_eq (hlt a ha) (hlt b hb) h) hnd

/-! ### The color map from a partition into listed layers -/

/-- The listed sets: 8 pairwise disjoint nonempty sets of vertices below `N`. -/
def partBase (sols : List ℕ) (N : ℕ) : Bool :=
  sols.length == 8 &&
    (List.range 8).all fun i => sols.getD i 0 != 0 && decide (sols.getD i 0 < 2 ^ N) &&
      (List.range 8).all fun j => i == j || sols.getD i 0 &&& sols.getD j 0 == 0

/-- Vertex `v < N` has color `g v = slot v of PG` in `1..8` and lies in `sols[g v − 1]`. -/
def partCol (sols : List ℕ) (PG : ℕ) : ℕ → Bool
  | 0 => true
  | v + 1 => partCol sols PG v && Nat.ble 1 (slotW PG 4 v) && Nat.ble (slotW PG 4 v) 8 &&
      (sols.getD (slotW PG 4 v - 1) 0).testBit v

theorem partCol_spec {sols : List ℕ} {PG : ℕ} :
    ∀ N, partCol sols PG N = true → ∀ v < N, 1 ≤ slotW PG 4 v ∧ slotW PG 4 v ≤ 8 ∧
        (sols.getD (slotW PG 4 v - 1) 0).testBit v = true := by
  intro N
  induction N with
  | zero => intro _ v hv; omega
  | succ N ih =>
    intro h v hv
    simp only [partCol, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · exact ih h1 v hv
    · exact ⟨h2, h3, h4⟩

/-- **The colors are forced up to a permutation.** If `f` (nonzero on the vertices `< N`) has
each color class `{v < N | f v = c}`, `c ≠ 0`, among the listed sets, then `f = ρ ∘ g` for a map
`ρ` injective on `1..8` without the value `0`. -/
theorem exists_rho {sols : List ℕ} {PG N : ℕ} (hb : partBase sols N = true)
    (hp : partCol sols PG N = true) (f : ℕ → Fin 9) (hf0 : ∀ v < N, f v ≠ 0)
    (hcls : ∀ v < N, ∃ m ∈ sols, ∀ w, (w < N ∧ f w = f v) ↔ m.testBit w = true) :
    ∃ ρ : ℕ → Fin 9, (∀ v < N, f v = ρ (slotW PG 4 v)) ∧
      (∀ k ∈ Icc 1 8, ∀ k' ∈ Icc 1 8, ρ k = ρ k' → k = k') ∧ ∀ k ∈ Icc 1 8, ρ k ≠ 0 := by
  simp only [partBase, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true] at hb
  obtain ⟨hlen, hb⟩ := hb
  have hcol := partCol_spec N hp
  have huniq : ∀ i < 8, ∀ j < 8, ∀ v, (sols.getD i 0).testBit v = true →
      (sols.getD j 0).testBit v = true → i = j := by
    intro i hi j hj v h1 h2
    rcases (hb i hi).2 j hj with h | h
    · exact h
    · have := congrArg (fun x => x.testBit v) h
      simp only [Nat.testBit_land, h1, h2, Bool.and_self, Nat.zero_testBit] at this
      exact absurd this (by decide)
  have hmem : ∀ m ∈ sols, ∃ i < 8, m = sols.getD i 0 := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ⟨i, hlen ▸ hi, (List.getD_eq_getElem _ _ hi).symm⟩
  -- the class of the color of `v` is the listed set of `v`
  have hclass : ∀ v < N, ∀ w, (w < N ∧ f w = f v) ↔
      (sols.getD (slotW PG 4 v - 1) 0).testBit w = true := by
    intro v hv w
    obtain ⟨m, hm, hmc⟩ := hcls v hv
    obtain ⟨i, hi, rfl⟩ := hmem m hm
    have hvi := (hmc v).mp ⟨hv, rfl⟩
    have := huniq i hi _ (by have := hcol v hv; omega) v hvi (hcol v hv).2.2
    rw [← this]
    exact hmc w
  -- a vertex of each color
  have hpick : ∀ k ∈ Icc 1 8, ∃ v < N, slotW PG 4 v = k := by
    intro k hk
    simp only [mem_Icc] at hk
    have hk8 : k - 1 < 8 := by omega
    obtain ⟨v, hv⟩ : ∃ v, (sols.getD (k - 1) 0).testBit v = true := by
      by_contra hall
      push Not at hall
      exact (hb _ hk8).1.1 (Nat.eq_of_testBit_eq fun i => by simpa using hall i)
    have hvN : v < N := by
      by_contra hvN
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb _ hk8).1.2
        (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hv
      exact absurd hv (by decide)
    refine ⟨v, hvN, ?_⟩
    have := huniq _ (by have := hcol v hvN; omega) _ hk8 v (hcol v hvN).2.2 hv
    have := hcol v hvN
    omega
  choose! pk hpkN hpkg using hpick
  refine ⟨fun k => f (pk k), fun v hv => ?_, fun k hk k' hk' he => ?_, fun k hk => hf0 _ (hpkN k hk)⟩
  · have hk : slotW PG 4 v ∈ Icc 1 8 := mem_Icc.mpr ⟨(hcol v hv).1, (hcol v hv).2.1⟩
    have h1 := (hcol _ (hpkN _ hk)).2.2
    rw [hpkg _ hk] at h1
    exact ((hclass v hv _).mpr h1).2.symm
  · have h1 := (hclass _ (hpkN k hk) (pk k')).mp ⟨hpkN k' hk', he.symm⟩
    rw [hpkg k hk] at h1
    have h2 := (hcol _ (hpkN k' hk')).2.2
    rw [hpkg k' hk'] at h2
    simp only [mem_Icc] at hk hk'
    have := huniq _ (by omega) _ (by omega) _ h1 h2
    omega

/-- The symbol permutation `0 ↦ 0`, `k ↦ ρ k`. -/
theorem exists_tau (ρ : ℕ → Fin 9) (hinj : ∀ k ∈ Icc 1 8, ∀ k' ∈ Icc 1 8, ρ k = ρ k' → k = k')
    (hρ0 : ∀ k ∈ Icc 1 8, ρ k ≠ 0) :
    ∃ τ : Equiv.Perm (Fin 9), τ 0 = 0 ∧ ∀ k (hk : 1 ≤ k) (hk' : k ≤ 8),
      τ ⟨k, by omega⟩ = ρ k := by
  let hfun : Fin 9 → Fin 9 := fun x => if (x : ℕ) = 0 then 0 else ρ x
  have hhinj : Function.Injective hfun := by
    intro x y hxy
    simp only [hfun] at hxy
    have hx9 := x.2; have hy9 := y.2
    split_ifs at hxy with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hρ0 y (mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact absurd hxy (hρ0 x (mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Fin.ext (hinj x (mem_Icc.mpr ⟨by omega, by omega⟩) y
        (mem_Icc.mpr ⟨by omega, by omega⟩) hxy)
  refine ⟨Equiv.ofBijective hfun (Finite.injective_iff_bijective.mp hhinj), by simp [hfun],
    fun k hk hk' => ?_⟩
  show hfun _ = _
  simp only [hfun]
  rw [ite_eq_right (by omega)]

end MdsQ9.Chain
