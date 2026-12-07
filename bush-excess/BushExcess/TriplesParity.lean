/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import BushExcess.Defs
public import BushExcess.GardinerParity

/-!
# Lemma 2 in Gardiner's strengthened form

Bridge from Gardiner's `parity_bound` (`BushExcess/GardinerParity.lean`, an exact pair design in
the form `ExactDesign.IsDesign B (q + 1) 2 1`, counting collinear triples as a set of 3-subsets)
to the form of `triples_lemma` (every pair of distinct points in exactly one block, collinear
triples counted by `transversalTriples`).
-/

@[expose] public section

namespace BushExcess.TriplesParity

open Finset

/-- Blocks of size `q + 1` covering every pair of distinct points exactly once form an exact
pair design in Gardiner's sense. -/
theorem isDesign_of_unique {P ι : Type} [DecidableEq P] [Fintype ι] {q : ℕ}
    {B : ι → Finset P} (hB : ∀ b, (B b).card = q + 1)
    (hpair : ∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) :
    GardinerParity.ExactDesign.IsDesign B (q + 1) 2 1 := by
  refine ⟨hB, ?_⟩
  intro T hT
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  obtain ⟨b, hb, huniq⟩ := hpair x y hxy
  unfold GardinerParity.indexedSubsetDegree
  rw [Finset.card_eq_one]
  refine ⟨b, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨fun h => huniq i h, fun h => by subst h; exact hb⟩

/-- Lemma 2 (Gardiner), strengthened form: `q² − 1 ≤ (4q − 2) · T(X)`. -/
theorem triplesParityBound :
  ∀ (P ι : Type) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ) (B : ι → Finset P)
    (X : Finset P),
    Odd q → 3 ≤ q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      q ^ 2 - 1 ≤ (4 * q - 2) * transversalTriples B X := by
  intro P ι _ _ _ q B X ho hq hP hB hpair hX
  have hL := isDesign_of_unique (q := q) hB hpair
  have h := GardinerParity.parity_bound hq ho (L := B) hP hL hX
  rw [GardinerParity.collinear_count hL X] at h
  exact h

end BushExcess.TriplesParity
