/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs

/-!
# From arcs to orthogonal arrays (Folgerungen 2 and 3 of Satz K)

* `IsOA.restrict`: deleting columns keeps an orthogonal array of index 1 (same strength).
* `IsOA.layer`: the words with a fixed symbol in the last column, with that column deleted, form an
  orthogonal array of strength one less (the derived array).
* `isArc_of_isOA_four`: an orthogonal array of strength 4 with `q + 2` columns gives a Laguerre
  plane of order `q` (its layer `w (last) = 0`) with a `(q + 1)`-arc (any word with `w (last) = 1`,
  last column deleted).
* `no_oa_four_of_no_arc`, `oa_length_le_of_no_arc`: the two corollaries, from Satz K as a
  hypothesis.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ}

/-- Deleting columns: the restrictions `w ∘ e` of the words of an orthogonal array of strength `t`
and index 1 to the columns `e` form an orthogonal array of strength `t` and index 1. -/
theorem IsOA.restrict {n m t : ℕ} (hq : 0 < q) {C : Finset (Fin n → Fin q)} (hC : IsOA t C)
    (e : Fin m ↪ Fin n) : IsOA t (C.image fun w => w ∘ e) := by
  intro S hS a
  set a' : Fin n → Fin q := Function.extend e a (fun _ => ⟨0, hq⟩) with ha'
  have ha'e : ∀ i, a' (e i) = a i := fun i => e.injective.extend_apply _ _ i
  obtain ⟨w, ⟨hwC, hwS⟩, hwu⟩ := hC (S.map e) (by simp [hS]) a'
  refine ⟨w ∘ e, ⟨mem_image_of_mem _ hwC, fun i hi => ?_⟩, ?_⟩
  · simpa [ha'e] using hwS (e i) (mem_map_of_mem e hi)
  · rintro v ⟨hv, hvS⟩
    obtain ⟨u, huC, rfl⟩ := mem_image.1 hv
    have : u = w := hwu u ⟨huC, by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
      simpa [ha'e] using hvS i hi⟩
    rw [this]

/-- The derived array: the words of `C` with symbol `x` in the last column, with that column
deleted, form an orthogonal array of strength `t` if `C` has strength `t + 1`. -/
theorem IsOA.layer {n t : ℕ} {C : Finset (Fin (n + 1) → Fin q)} (hC : IsOA (t + 1) C)
    (x : Fin q) :
    IsOA t ((C.filter fun w => w (Fin.last n) = x).image fun w => w ∘ Fin.castSucc) := by
  intro S hS a
  have hlast : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  obtain ⟨w, ⟨hwC, hwS⟩, hwu⟩ :=
    hC (insert (Fin.last n) (S.map Fin.castSuccEmb)) (by simp [card_insert_of_notMem hlast, hS])
      (Fin.snoc a x)
  have hwx : w (Fin.last n) = x := by simpa using hwS (Fin.last n) (mem_insert_self _ _)
  refine ⟨w ∘ Fin.castSucc, ⟨mem_image_of_mem _ (mem_filter.2 ⟨hwC, hwx⟩), fun i hi => ?_⟩, ?_⟩
  · simpa using hwS (Fin.castSucc i) (mem_insert_of_mem (mem_map_of_mem _ hi))
  · rintro v ⟨hv, hvS⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    obtain ⟨huC, hux⟩ := mem_filter.1 hu
    have : u = w := hwu u ⟨huC, by
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simpa using hux
      · obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
        simpa using hvS i hi⟩
    rw [this]

/-- An orthogonal array of strength 4 and index 1 with `q + 2` columns over `q ≥ 2` symbols gives
a Laguerre plane of order `q` with a `(q + 1)`-arc. -/
theorem isArc_of_isOA_four (hq : 2 ≤ q) {C : Finset (Fin (q + 2) → Fin q)} (hC : IsOA 4 C) :
    ∃ L : Finset (Fin (q + 1) → Fin q), IsOA 3 L ∧ ∃ K, IsArc L K := by
  have h0 : 0 < q := by omega
  set x0 : Fin q := ⟨0, h0⟩
  set x1 : Fin q := ⟨1, by omega⟩
  refine ⟨_, hC.layer x0, ?_⟩
  -- a word with symbol `1` in the last column
  obtain ⟨S4, -, hS4⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (q + 2)))) (n := 4)
    (by simp; omega)
  obtain ⟨S, hSsub, hS⟩ : ∃ S : Finset (Fin (q + 2)), Fin.last (q + 1) ∈ S ∧ S.card = 4 := by
    by_cases h : Fin.last (q + 1) ∈ S4
    · exact ⟨S4, h, hS4⟩
    · obtain ⟨j, hj⟩ : S4.Nonempty := card_pos.1 (by omega)
      refine ⟨insert (Fin.last (q + 1)) (S4.erase j), mem_insert_self _ _, ?_⟩
      rw [card_insert_of_notMem (fun h' => h (mem_of_mem_erase h')), card_erase_of_mem hj, hS4]
  obtain ⟨w1, ⟨hw1C, hw1S⟩, -⟩ := hC S hS (fun _ => x1)
  have hw1 : w1 (Fin.last (q + 1)) = x1 := hw1S _ hSsub
  refine ⟨w1 ∘ Fin.castSucc, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  obtain ⟨hwC, hw0⟩ := mem_filter.1 hw
  by_contra hlt
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := univ.filter fun j =>
    (w ∘ Fin.castSucc) j = (w1 ∘ Fin.castSucc) j) (n := 4) (by omega)
  obtain ⟨u, -, hu⟩ := hC (A.map Fin.castSuccEmb) (by simp [hAc]) w1
  have hw_eq : w = w1 := by
    have e1 := hu w ⟨hwC, by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
      simpa using (mem_filter.1 (hA hi)).2⟩
    have e2 := hu w1 ⟨hw1C, fun _ _ => rfl⟩
    rw [e1, e2]
  have : x0 = x1 := by rw [← hw0, ← hw1, hw_eq]
  simp [x0, x1] at this

/-- Folgerung 2 from Satz K: for odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1
with `q + 2` columns. -/
theorem no_oa_four_of_no_arc
    (hK : ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
      ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5)
    (q : ℕ) (hq : Odd q) (h7 : 7 ≤ q) (C : Finset (Fin (q + 2) → Fin q)) : ¬ IsOA 4 C := by
  intro hC
  obtain ⟨L, hL, K, hKL⟩ := isArc_of_isOA_four (by omega) hC
  have := hK q hq L hL K hKL
  omega

/-- Folgerung 3 from Satz K: for odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1
has at most `q + t - 3` columns (fix `t - 4` columns, delete the surplus columns). -/
theorem oa_length_le_of_no_arc
    (hK : ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
      ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5)
    (q t n : ℕ) (hq : Odd q) (h7 : 7 ≤ q) (ht : 4 ≤ t) (C : Finset (Fin n → Fin q))
    (hC : IsOA t C) : n ≤ q + t - 3 := by
  by_contra hn
  have key : ∀ t, 4 ≤ t → ∀ (n : ℕ) (C : Finset (Fin n → Fin q)), IsOA t C → q + t - 2 ≤ n →
      False := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro n C hC hn
      have h4 := hC.restrict (by omega) (Fin.castLEEmb (show q + 2 ≤ n by omega))
      exact no_oa_four_of_no_arc hK q hq h7 _ h4
    | succ t ht ih =>
      intro n C hC hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact ih n' _ (hC.layer ⟨0, by omega⟩) (by omega)
  exact key t ht n C hC (by omega)

end LaguerreArcs
