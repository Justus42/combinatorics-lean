/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Step

/-!
# The counting step (stage 4, part 2)

`LEAN_MDS_Q9_STUFE4A_OPUS.md` §4.3 of `covering-arrays-theory`. For a code `Z` of length `n` the
*candidates* `candSet t Z` are the words that agree with every word of `Z` in at most `t`
coordinates (distance at least `n − t`).

* `radius_of_count`: let `Y` be a code of length `n + 1` with `9^(t+1)` words and minimum distance
  `n − t + 1`, `t + 2 ≤ n`. If every layer `layer a Y` (the words with last symbol `a`, last
  coordinate deleted) has at most `9^(t+1) − 9^t` candidates, then every word of length `n + 1`
  is within distance `n − t − 1` of `Y`.

  Proof. Write `x = (u, a)`. If `u` is no candidate of `layer a Y`, some `v` with `(v, a) ∈ Y` has
  distance `< n − t` from `u`. Otherwise: the prefixes of the words of `Y` with last symbol
  `≠ a` (`otherPref a Y`, `9^(t+1) − 9^t` of them) are candidates of `layer a Y`
  (`otherPref_sub`); by the bound they are all of them, so `u = initW w` with `w ∈ Y`, and
  `x` and `w` differ only in the last coordinate.
* `card_candSet_equiv`: the number of candidates is invariant under code equivalence.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- The candidates of `Z`: the words with distance at least `n − t` from every word of `Z`. -/
def candSet {n : ℕ} (t : ℕ) (Z : Finset (Fin n → Fin 9)) : Finset (Fin n → Fin 9) :=
  univ.filter fun u => ∀ z ∈ Z, n - t ≤ hammingDist u z

theorem mem_candSet {n t : ℕ} {Z : Finset (Fin n → Fin 9)} {u : Fin n → Fin 9} :
    u ∈ candSet t Z ↔ ∀ z ∈ Z, n - t ≤ hammingDist u z := by
  simp [candSet]

/-- The prefixes of the words with last symbol `≠ a`. -/
def otherPref {n : ℕ} (a : Fin 9) (Y : Finset (Fin (n + 1) → Fin 9)) : Finset (Fin n → Fin 9) :=
  (Y.filter fun w => w (Fin.last n) ≠ a).image initW

theorem card_otherPref {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) (ht : t < n) (a : Fin 9) :
    (otherPref a Y).card = 9 ^ (t + 1) - 9 ^ t := by
  have ha := card_layer hY ht.le a
  have hsum := card_filter_add_card_filter_not (s := Y) (fun w => w (Fin.last n) = a)
  rw [ha, hY.1] at hsum
  unfold otherPref
  rw [card_image_of_injOn]
  · simp only [ne_eq]; omega
  intro x hx y hy hxy
  exact eq_of_initW hY (by omega) (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy

/-- The words of the other layers are candidates of layer `a`. -/
theorem otherPref_sub {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) (a : Fin 9) :
    otherPref a Y ⊆ candSet t (layer a Y) := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
  rw [mem_filter] at hw
  rw [mem_candSet]
  intro v hv
  rw [mem_layer] at hv
  have hne : w ≠ snocW v a := fun h => hw.2 (by rw [h, snocW_last])
  have h1 := hY.2 w hw.1 _ hv hne
  rw [hammingDist_last, snocW_last, initW_snocW] at h1
  split_ifs at h1 <;> omega

/-- **Counting step.** -/
theorem radius_of_count {n t : ℕ} (ht : t + 2 ≤ n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1))
    (hK : ∀ a : Fin 9, (candSet t (layer a Y)).card ≤ 9 ^ (t + 1) - 9 ^ t) :
    ∀ x : Fin (n + 1) → Fin 9, ∃ y ∈ Y, hammingDist x y ≤ n - t - 1 := by
  intro x
  set a := x (Fin.last n)
  by_cases hu : initW x ∈ candSet t (layer a Y)
  · have heq : otherPref a Y = candSet t (layer a Y) :=
      eq_of_subset_of_card_le (otherPref_sub hY a)
        (by rw [card_otherPref hY (by omega) a]; exact hK a)
    rw [← heq] at hu
    obtain ⟨w, hw, he⟩ := mem_image.mp hu
    refine ⟨w, (mem_filter.mp hw).1, ?_⟩
    rw [hammingDist_last, he, hammingDist_self]
    split_ifs <;> omega
  · rw [mem_candSet] at hu
    push Not at hu
    obtain ⟨v, hv, hd⟩ := hu
    refine ⟨snocW v a, mem_layer.mp hv, ?_⟩
    rw [hammingDist_last, snocW_last, initW_snocW]
    simp only [a, ne_eq, not_true_eq_false, ite_false, zero_add]
    omega

/-! ### Invariance -/

theorem candSet_image {n t : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (Z : Finset (Fin n → Fin 9)) :
    candSet t (Z.image (equivMap σ π)) = (candSet t Z).image (equivMap σ π) := by
  ext u
  simp only [mem_candSet, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    refine ⟨equivMapInv σ π u, fun z hz => ?_, equivMap_inv σ π u⟩
    have := h z hz
    rwa [← equivMap_inv σ π u, hammingDist_equivMap] at this
  · rintro ⟨v, hv, rfl⟩ z hz
    rw [hammingDist_equivMap]
    exact hv z hz

theorem equivMap_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) :
    Function.Injective (equivMap σ π) := by
  intro x y h
  have := hammingDist_equivMap σ π x y
  rw [h, hammingDist_self] at this
  exact hammingDist_eq_zero.mp this.symm

/-- **The number of candidates is invariant under code equivalence.** -/
theorem card_candSet_equiv {n t : ℕ} {Z W : Finset (Fin n → Fin 9)} (h : CodeEquiv Z W) :
    (candSet t W).card = (candSet t Z).card := by
  obtain ⟨σ, π, rfl⟩ := h
  rw [show (Z.image fun w j => π j (w (σ j))) = Z.image (equivMap σ π) from rfl, candSet_image,
    card_image_of_injective _ (equivMap_injective σ π)]

/-- Candidates listed: a list containing the number of every candidate bounds their number. -/
theorem card_candSet_le {n t : ℕ} {Z : Finset (Fin n → Fin 9)} {L : List ℕ}
    (h : ∀ u : Fin n → Fin 9, (∀ z ∈ Z, n - t ≤ hammingDist u z) → enc u ∈ L) :
    (candSet t Z).card ≤ L.length := by
  refine (card_le_card fun u hu => enc_mem_ofList (h u (mem_candSet.mp hu))).trans
    (card_ofList_le n L)

end MdsQ9.Chain
