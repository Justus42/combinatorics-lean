/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Reduction.Basic

/-!
# The layer lemma and invariance (building plan §1.2)

For an MDS code `C` of length `n + 1` with `9^(t+1)` words and minimum distance `n − t + 1`:

* every symbol occurs exactly `9^t` times in the last coordinate (`card_layer`);
* the *shortening* `shorten C` (words with last symbol `0`, last coordinate deleted) is an MDS
  code of length `n` with `9^t` words and the same minimum distance (`isCode_shorten`);
* every word with another last symbol has, on the first `n` coordinates, distance at least
  `n − t` from every word of the shortening (`far_of_layer`).

Hence (`no_code_of_radius`): if every MDS code of length `n` with `9^t` words has covering
radius at most `n − t − 1`, there is no MDS code of length `n + 1` with `9^(t+1)` words.

Invariance: a coordinate permutation together with symbol permutations per coordinate
(`CodeEquiv`) keeps distances; extended by the identity on the last coordinate it commutes with
shortening (`shorten_image_ext`).
-/

@[expose] public section

namespace MdsQ9

open Finset

/-! ### Words of length `n + 1` -/

/-- The first `n` coordinates. -/
def initW {n : ℕ} (w : Fin (n + 1) → Fin 9) : Fin n → Fin 9 := fun j => w j.castSucc

/-- Appending a last coordinate. -/
def snocW {n : ℕ} (u : Fin n → Fin 9) (a : Fin 9) : Fin (n + 1) → Fin 9 := Fin.snoc u a

theorem initW_snocW {n : ℕ} (u : Fin n → Fin 9) (a : Fin 9) : initW (snocW u a) = u := by
  funext j; simp [initW, snocW]

theorem snocW_last {n : ℕ} (u : Fin n → Fin 9) (a : Fin 9) : snocW u a (Fin.last n) = a := by
  simp [snocW]

theorem snocW_initW {n : ℕ} (w : Fin (n + 1) → Fin 9) : snocW (initW w) (w (Fin.last n)) = w := by
  funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [snocW, initW]

theorem hammingDist_last {n : ℕ} (x y : Fin (n + 1) → Fin 9) :
    hammingDist x y =
      (if x (Fin.last n) ≠ y (Fin.last n) then 1 else 0) + hammingDist (initW x) (initW y) := by
  rw [hammingDist_succAbove x y (Fin.last n), Fin.succAbove_last]
  rfl

theorem hammingDist_snocW {n : ℕ} (u v : Fin n → Fin 9) (a b : Fin 9) :
    hammingDist (snocW u a) (snocW v b) = (if a ≠ b then 1 else 0) + hammingDist u v := by
  rw [hammingDist_last]; simp [snocW_last, initW_snocW]

/-! ### Counting by agreement -/

/-- If any two words of `C` that agree on `S` are equal, `C` has at most `9^|S|` words. -/
theorem card_le_of_agree {n : ℕ} (C : Finset (Fin n → Fin 9)) (S : Finset (Fin n))
    (h : ∀ x ∈ C, ∀ y ∈ C, (∀ j ∈ S, x j = y j) → x = y) : C.card ≤ 9 ^ S.card := by
  have := card_le_card_of_injOn (s := C) (t := (univ : Finset (S → Fin 9)))
    (fun w (j : S) => w j) (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun x hx y hy hxy => h x hx y hy fun j hj => congrFun hxy ⟨j, hj⟩)
  simpa [Fintype.card_coe] using this

/-- The coordinates `0, …, t − 1`. -/
def lowCols (n t : ℕ) : Finset (Fin (n + 1)) := univ.filter fun j : Fin (n + 1) => (j : ℕ) < t

theorem card_lowCols {n t : ℕ} (ht : t ≤ n) : (lowCols n t).card = t := by
  unfold lowCols
  rw [Fin.card_filter_val_lt]; omega

/-- The coordinates `0, …, t − 1` and the last one. -/
def frame (n t : ℕ) : Finset (Fin (n + 1)) := insert (Fin.last n) (lowCols n t)

theorem card_frame {n t : ℕ} (ht : t ≤ n) : (frame n t).card = t + 1 := by
  unfold frame
  rw [card_insert_of_notMem (by simp [lowCols]; omega), card_lowCols ht]

/-- Every symbol occurs `9^t` times in the last coordinate of an MDS code. -/
theorem card_layer {n t : ℕ} {C : Finset (Fin (n + 1) → Fin 9)}
    (hC : IsCode C (9 ^ (t + 1)) (n - t + 1)) (ht : t ≤ n) (a : Fin 9) :
    (C.filter fun w => w (Fin.last n) = a).card = 9 ^ t := by
  have hle : ∀ b : Fin 9, (C.filter fun w => w (Fin.last n) = b).card ≤ 9 ^ t := by
    intro b
    rw [← card_lowCols (n := n) ht]
    refine card_le_of_agree _ _ fun x hx y hy hxy => ?_
    simp only [mem_filter] at hx hy
    refine eq_of_agree (k := t + 1) (by rwa [show n + 1 - (t + 1) = n - t by omega]) (by omega)
      (frame n t) (card_frame ht) hx.1 hy.1 fun j hj => ?_
    simp only [frame, mem_insert] at hj
    rcases hj with rfl | hj
    · rw [hx.2, hy.2]
    · exact hxy j hj
  have hsum : ∑ b : Fin 9, (C.filter fun w => w (Fin.last n) = b).card = 9 ^ (t + 1) := by
    rw [← hC.1, ← card_biUnion]
    · congr 1; ext w; simp
    · intro b _ b' _ hbb'
      simp only [Function.onFun]
      rw [disjoint_filter]; intro w _ h1 h2; exact hbb' (h1 ▸ h2)
  by_contra hne
  have hlt : (C.filter fun w => w (Fin.last n) = a).card < 9 ^ t := lt_of_le_of_ne (hle a) hne
  have : ∑ b : Fin 9, (C.filter fun w => w (Fin.last n) = b).card < ∑ _b : Fin 9, 9 ^ t :=
    sum_lt_sum (fun b _ => hle b) ⟨a, mem_univ _, hlt⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [hsum, pow_succ] at this
  omega

/-! ### Shortening -/

/-- The shortening at the last coordinate, symbol `0`. -/
def shorten {n : ℕ} (C : Finset (Fin (n + 1) → Fin 9)) : Finset (Fin n → Fin 9) :=
  (C.filter fun w => w (Fin.last n) = 0).image initW

theorem mem_shorten {n : ℕ} {C : Finset (Fin (n + 1) → Fin 9)} {u : Fin n → Fin 9} :
    u ∈ shorten C ↔ snocW u 0 ∈ C := by
  unfold shorten
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, h0⟩, rfl⟩; rwa [← h0, snocW_initW]
  · intro h; exact ⟨_, ⟨h, snocW_last u 0⟩, initW_snocW u 0⟩

theorem isCode_shorten {n t : ℕ} {C : Finset (Fin (n + 1) → Fin 9)}
    (hC : IsCode C (9 ^ (t + 1)) (n - t + 1)) (ht : t ≤ n) :
    IsCode (shorten C) (9 ^ t) (n - t + 1) := by
  have key : ∀ x ∈ C.filter (fun w => w (Fin.last n) = 0), ∀ y ∈ C.filter (fun w => w (Fin.last n) = 0),
      hammingDist (initW x) (initW y) = hammingDist x y := by
    intro x hx y hy
    simp only [mem_filter] at hx hy
    rw [hammingDist_last x y, hx.2, hy.2]; simp
  refine ⟨?_, ?_⟩
  · unfold shorten
    rw [card_image_of_injOn, card_layer hC ht]
    intro x hx y hy hxy
    by_contra hne
    have h1 := hC.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    rw [← key x hx y hy, show initW x = initW y from hxy, hammingDist_self] at h1
    omega
  · unfold shorten
    simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [key x hx y hy]
    exact hC.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 fun h => hne (h ▸ rfl)

/-- Words of another layer are far from the shortening on the first `n` coordinates. -/
theorem far_of_layer {n t : ℕ} {C : Finset (Fin (n + 1) → Fin 9)}
    (hC : IsCode C (9 ^ (t + 1)) (n - t + 1)) {w : Fin (n + 1) → Fin 9} (hw : w ∈ C)
    (hl : w (Fin.last n) ≠ 0) : ∀ y ∈ shorten C, n - t ≤ hammingDist (initW w) y := by
  intro y hy
  rw [mem_shorten] at hy
  have h1 := hC.2 w hw _ hy (by intro h; apply hl; rw [h, snocW_last])
  rw [hammingDist_last, snocW_last, initW_snocW] at h1
  split_ifs at h1
  omega

/-- **Radius ⇒ no extension.** -/
theorem no_code_of_radius {n t : ℕ} (ht : t + 1 ≤ n)
    (hR : ∀ Y : Finset (Fin n → Fin 9), IsCode Y (9 ^ t) (n - t + 1) →
      ∀ u : Fin n → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ n - t - 1)
    (C : Finset (Fin (n + 1) → Fin 9)) : ¬ IsCode C (9 ^ (t + 1)) (n - t + 1) := by
  intro hC
  have h0 := card_layer hC (by omega) 0
  obtain ⟨w, hw, hl⟩ : ∃ w ∈ C, w (Fin.last n) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : C.filter (fun w => w (Fin.last n) = 0) = C := filter_true_of_mem hall
    rw [this, hC.1, pow_succ] at h0
    have : 0 < 9 ^ t := by positivity
    omega
  obtain ⟨y, hy, hd⟩ := hR _ (isCode_shorten hC (by omega)) (initW w)
  have := far_of_layer hC hw hl y hy
  omega

/-! ### Invariance -/

/-- The map of a code equivalence: `w ↦ (π j (w (σ j)))_j`. -/
def equivMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (w : Fin n → Fin 9) : Fin n → Fin 9 := fun j => π j (w (σ j))

/-- Its inverse. -/
def equivMapInv {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (w : Fin n → Fin 9) : Fin n → Fin 9 := fun i => (π (σ.symm i)).symm (w (σ.symm i))

theorem equivMap_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (w : Fin n → Fin 9) : equivMap σ π (equivMapInv σ π w) = w := by
  funext j; simp [equivMap, equivMapInv]

theorem hammingDist_equivMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (x y : Fin n → Fin 9) : hammingDist (equivMap σ π x) (equivMap σ π y) = hammingDist x y := by
  unfold hammingDist equivMap
  rw [← card_map σ.toEmbedding]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, EmbeddingLike.apply_eq_iff_eq,
    Equiv.toEmbedding_apply, mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro h; exact ⟨σ.symm i, by simpa using h, by simp⟩

/-- Covering radius is invariant: if `D = φ(C)` for an equivalence map `φ`, a radius bound for
`D` gives the same bound for `C`. -/
theorem radius_of_equivMap {n r : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    {C D : Finset (Fin n → Fin 9)} (hCD : ∀ c ∈ D, ∃ c' ∈ C, equivMap σ π c' = c)
    (hD : ∀ u, ∃ c ∈ D, hammingDist u c ≤ r) : ∀ u, ∃ c ∈ C, hammingDist u c ≤ r := by
  intro u
  obtain ⟨c, hc, hd⟩ := hD (equivMap σ π u)
  obtain ⟨c', hc', rfl⟩ := hCD c hc
  exact ⟨c', hc', by rwa [hammingDist_equivMap] at hd⟩

/-- An equivalence on the first `n` coordinates, extended by the identity on the last one. -/
def extMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (w : Fin (n + 1) → Fin 9) : Fin (n + 1) → Fin 9 :=
  snocW (equivMap σ π (initW w)) (w (Fin.last n))

theorem hammingDist_extMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (x y : Fin (n + 1) → Fin 9) : hammingDist (extMap σ π x) (extMap σ π y) = hammingDist x y := by
  rw [extMap, extMap, hammingDist_snocW, hammingDist_equivMap, hammingDist_last]

theorem extMap_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) :
    Function.Injective (extMap σ π) := by
  intro x y h
  have := hammingDist_extMap σ π x y
  rw [h, hammingDist_self] at this
  exact hammingDist_eq_zero.mp this.symm

theorem isCode_extMap {n M d : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    {C : Finset (Fin (n + 1) → Fin 9)} (hC : IsCode C M d) : IsCode (C.image (extMap σ π)) M d := by
  refine ⟨by rw [card_image_of_injective _ (extMap_injective σ π), hC.1], ?_⟩
  simp only [mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [hammingDist_extMap]
  exact hC.2 x hx y hy fun h => hne (h ▸ rfl)

theorem shorten_image_ext {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (C : Finset (Fin (n + 1) → Fin 9)) :
    shorten (C.image (extMap σ π)) = (shorten C).image (equivMap σ π) := by
  ext u
  simp only [mem_shorten, mem_image]
  constructor
  · rintro ⟨w, hw, he⟩
    have hl : w (Fin.last n) = 0 := by
      have := congrFun he (Fin.last n); simpa [extMap, snocW_last] using this
    refine ⟨initW w, ?_, ?_⟩
    · rw [← hl, snocW_initW]; exact hw
    · have := congrArg initW he; simpa [extMap, initW_snocW] using this
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, by simp [extMap, initW_snocW, snocW_last]⟩

theorem radius_of_extMap {n r : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    {C : Finset (Fin (n + 1) → Fin 9)}
    (hD : ∀ u, ∃ c ∈ C.image (extMap σ π), hammingDist u c ≤ r) :
    ∀ u, ∃ c ∈ C, hammingDist u c ≤ r := by
  intro u
  obtain ⟨c, hc, hd⟩ := hD (extMap σ π u)
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  exact ⟨c', hc', by rwa [hammingDist_extMap] at hd⟩

end MdsQ9
