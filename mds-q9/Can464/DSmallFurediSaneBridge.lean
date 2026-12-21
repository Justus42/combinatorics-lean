/-
Stage 2 of LEAN-SATZ-D: the hypothesis `FurediOutstanding q` of `DSmallChallenge.lean` follows for
every `q ≥ 2` from `furedi_sane_deletion` (Füredi 1989, Thm. 2.1, proof after Sane 1991, Lean by
Rob Gardiner, copied into `DSmallFurediSane.lean`). Hence Theorem D and its supplement hold without
that hypothesis (`DSmallFurediSaneChallenge.lean`).

This file is our own code; it does not copy anything from `renidrag/covering`.
-/
module

public import Mathlib
public import Can464.DSmallChallenge
public import Can464.DSmallFurediSaneChallenge
public import Can464.DSmallFurediSane
public import Can464.DSmallCount
public import Can464.DSmallPlane

@[expose] public section

namespace Can464.DSmall

open Finset FurediSane

/-- A family that covers every pair is a `Multicover.IsCover … 2 1` in Gardiner's sense. -/
theorem isCover_of_pairs {P ι : Type} [Fintype P] [DecidableEq P] [Fintype ι]
    {B : ι → Finset P} {q : ℕ} (hB : ∀ b, (B b).card = q + 1)
    (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) :
    Multicover.IsCover B (q + 1) 2 1 := by
  refine ⟨hB, ?_⟩
  intro X hX
  obtain ⟨p, p', hpp', rfl⟩ := card_eq_two.mp hX
  obtain ⟨b, hb, hb'⟩ := hcov p p' hpp'
  apply card_pos.mpr
  refine ⟨b, mem_filter.mpr ⟨mem_univ b, ?_⟩⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hb
  · rw [mem_singleton.mp hx]; exact hb'

/-- **Füredi's theorem** in the form of `DSmallChallenge.lean`, for every `q ≥ 2`. -/
theorem furediOutstanding (q : ℕ) (hq : 2 ≤ q) : FurediOutstanding q := by
  intro P ι _ _ _ B hP hι hB _ hcov
  classical
  obtain ⟨J, hJ, hD⟩ := furedi_sane_deletion (ι := ι) hq (B := B) (by rw [hP]; rfl)
    (isCover_of_pairs hB hcov) (by rw [hι]; rfl)
  -- one index lies outside `J`, and `J` is the rest
  have hlt : J.card < (univ : Finset ι).card := by
    rw [hJ, card_univ, hι]; unfold pointCount; omega
  obtain ⟨b₀, -, hb₀⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hJe : J = univ.erase b₀ := by
    apply eq_of_subset_of_card_le
    · intro j hj; exact mem_erase.mpr ⟨fun h => hb₀ (h ▸ hj), mem_univ j⟩
    · rw [card_erase_of_mem (mem_univ b₀), card_univ, hι, hJ]; unfold pointCount; omega
  have hmem (b : ι) : b ∈ J ↔ b ≠ b₀ := by rw [hJe]; simp
  refine ⟨b₀, fun p p' hpp' => ?_⟩
  have h1 := hD.2 {p, p'} (card_pair hpp')
  obtain ⟨j, hj⟩ := card_eq_one.mp h1
  have hjm : j ∈ univ.filter (fun i : J => ({p, p'} : Finset P) ⊆ B i.val) :=
    hj ▸ mem_singleton_self j
  have hjs : ({p, p'} : Finset P) ⊆ B j.val := (mem_filter.mp hjm).2
  refine ⟨j.val, ⟨(hmem j.val).mp j.property, hjs (by simp), hjs (by simp)⟩, ?_⟩
  rintro b ⟨hb, hpb, hp'b⟩
  have hbs : ({p, p'} : Finset P) ⊆ B b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hpb
    · rw [mem_singleton.mp hx]; exact hp'b
  have hbm : (⟨b, (hmem b).mpr hb⟩ : J) ∈
      univ.filter (fun i : J => ({p, p'} : Finset P) ⊆ B i.val) :=
    mem_filter.mpr ⟨mem_univ _, hbs⟩
  rw [hj] at hbm
  exact congrArg Subtype.val (mem_singleton.mp hbm)

/-- **Theorem D** without the Füredi hypothesis. -/
theorem satzDUnconditional : SatzDUnconditional := by
  intro q N A hodd hq3 hA
  exact satzD q N A (furediOutstanding q (by omega)) hodd hq3 hA

/-- **Supplement** without the Füredi hypothesis. -/
theorem satzDNoPlaneUnconditional : SatzDNoPlaneUnconditional := by
  intro q N A hq hnp hA
  exact satzDNoPlane q N A (furediOutstanding q hq) hq hnp hA

end Can464.DSmall
