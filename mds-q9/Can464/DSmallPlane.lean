/-
Glied L12 of the building plan `versuche/lean-satz-d-bauplan.md` and the supplement
`SatzDNoPlane` of `DSmallChallenge.lean`: the rows of an index-one orthogonal array `E` on the
columns `≠ 0` and the axes are the lines of a projective plane of order `q` in the sense of
Mathlib (`Configuration.ProjectivePlane`, `order = q`), for `q ≥ 2`. Hence, without a plane of
order `q`, no cut gives such an `E`, and `N ≥ q³ + 2q` (with `FurediOutstanding q`).
-/
module

public import Mathlib
public import Can464.DSmallChallenge
public import Can464.DSmallCut
public import Can464.DSmallCount

@[expose] public section

namespace Can464.DSmall

open Finset

variable {N q : ℕ} {A : Fin N → Fin (q + 2) → Fin q}

/-- Line type of the plane of `E` (row blocks of `E` and axes). -/
def PlaneLine (_A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) : Type :=
  {e // e ∈ E} ⊕ Fin (q + 1)

/-- The axis `i` as a line. -/
def axisLine (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) (i : Fin (q + 1)) :
    PlaneLine A E :=
  Sum.inr i

instance (E : Finset (Fin N)) : Fintype (PlaneLine A E) :=
  inferInstanceAs (Fintype ({e // e ∈ E} ⊕ Fin (q + 1)))

instance (E : Finset (Fin N)) : Membership (K3Coupling.Pt q) (PlaneLine A E) :=
  ⟨fun l p => p ∈ planeBlocks A E l⟩

theorem mem_planeLine {E : Finset (Fin N)} (p : K3Coupling.Pt q) (l : PlaneLine A E) :
    p ∈ l ↔ p ∈ planeBlocks A E l := Iff.rfl

theorem card_planeLine (E : Finset (Fin N)) (hE : E.card = q ^ 2) :
    Fintype.card (PlaneLine A E) = q ^ 2 + q + 1 := by
  change Fintype.card ({e // e ∈ E} ⊕ Fin (q + 1)) = _
  rw [Fintype.card_sum, Fintype.card_coe, hE, Fintype.card_fin]
  ring

/-- Nondegeneracy, for `q ≥ 2`. -/
theorem plane_nondegenerate {E : Finset (Fin N)} (hq : 2 ≤ q) (hE : E.card = q ^ 2)
    (hOA : IsOAE A E) : Configuration.Nondegenerate (K3Coupling.Pt q) (PlaneLine A E) := by
  have : Nontrivial (Fin (q + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have a₀ : Fin q := ⟨0, by omega⟩
  refine ⟨fun l => ?_, fun p => ?_, fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 => ?_⟩
  · rcases l with e | i
    · exact ⟨none, K3Coupling.none_notMem_rowBlock A e.1⟩
    · obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨some (j, a₀), fun h => hj ((K3Coupling.some_mem_axisBlock i j a₀).mp h)⟩
  · rcases p with _ | ⟨i, a⟩
    · obtain ⟨e, he⟩ : E.Nonempty := card_pos.mp (by rw [hE]; positivity)
      exact ⟨Sum.inl ⟨e, he⟩, K3Coupling.none_notMem_rowBlock A e⟩
    · obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨Sum.inr j, fun h => hj ((K3Coupling.some_mem_axisBlock j i a).mp h).symm⟩
  · by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · obtain ⟨c, -, hu⟩ := plane_exact hOA p₁ p₂ hp
      exact Or.inr ((hu l₁ ⟨h11, h21⟩).trans (hu l₂ ⟨h12, h22⟩).symm)

/-- The plane of `E` is a projective plane (for `q ≥ 2`). -/
@[instance_reducible]
noncomputable def planePP {E : Finset (Fin N)} (hq : 2 ≤ q) (hE : E.card = q ^ 2)
    (hOA : IsOAE A E) : Configuration.ProjectivePlane (K3Coupling.Pt q) (PlaneLine A E) :=
  letI hl : Configuration.HasLines (K3Coupling.Pt q) (PlaneLine A E) :=
    { plane_nondegenerate hq hE hOA with
      mkLine := fun {p₁ p₂} h => (plane_exact hOA p₁ p₂ h).exists.choose
      mkLine_ax := fun {p₁ p₂} h => (plane_exact hOA p₁ p₂ h).exists.choose_spec }
  { toHasPoints := Configuration.HasLines.hasPoints
      ((K3Coupling.card_Pt q).trans (card_planeLine E hE).symm)
    mkLine := hl.mkLine
    mkLine_ax := hl.mkLine_ax
    exists_config := by
      let i0 : Fin (q + 1) := ⟨0, by omega⟩
      let i1 : Fin (q + 1) := ⟨1, by omega⟩
      let i2 : Fin (q + 1) := ⟨2, by omega⟩
      let s0 : Fin q := ⟨0, by omega⟩
      let s1 : Fin q := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have hs : s1 ≠ s0 := by simp [s0, s1, Fin.ext_iff]
      obtain ⟨e, ⟨he, he0, -⟩, -⟩ := hOA i0 i1 h01 s1 s0
      refine ⟨some (i2, s0), none, some (i0, s0), (Sum.inl ⟨e, he⟩ : PlaneLine A E),
        (Sum.inr i0 : PlaneLine A E), (Sum.inr i1 : PlaneLine A E), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun h => h02 ((K3Coupling.some_mem_axisBlock i0 i2 s0).mp h).symm
      · exact fun h => h12 ((K3Coupling.some_mem_axisBlock i1 i2 s0).mp h).symm
      · exact K3Coupling.none_notMem_rowBlock A e
      · exact K3Coupling.none_mem_axisBlock i0
      · exact K3Coupling.none_mem_axisBlock i1
      · exact fun h => hs (he0.symm.trans ((K3Coupling.some_mem_rowBlock A e i0 s0).mp h))
      · exact (K3Coupling.some_mem_axisBlock i0 i0 s0).mpr rfl
      · exact fun h => h01 ((K3Coupling.some_mem_axisBlock i1 i0 s0).mp h) }

/-- **L12**: an index-one orthogonal array `E` of `q²` rows gives a projective plane of order `q`
(for `q ≥ 2`). -/
theorem hasProjectivePlane_of_oa {E : Finset (Fin N)} (hq : 2 ≤ q) (hE : E.card = q ^ 2)
    (hOA : IsOAE A E) : HasProjectivePlaneOfOrder q := by
  let pp := planePP hq hE hOA
  refine ⟨K3Coupling.Pt q, PlaneLine A E, inferInstance, pp, inferInstance, inferInstance, ?_⟩
  have h := Configuration.ProjectivePlane.pointCount_eq (K3Coupling.Pt q)
    (axisLine A E ⟨0, by omega⟩)
  have hc : Configuration.pointCount (K3Coupling.Pt q) (axisLine A E ⟨0, by omega⟩)
      = q + 1 := by
    unfold Configuration.pointCount
    change Nat.card (planeBlocks A E (Sum.inr ⟨0, by omega⟩)) = q + 1
    rw [Nat.card_eq_finsetCard, card_planeBlocks]
  omega

/-- **Supplement** (statement `SatzDNoPlane`). -/
theorem satzDNoPlane : SatzDNoPlane := by
  intro q N A hF hq hnp hA
  by_contra hlt
  obtain ⟨E, hE, hOA⟩ := exists_oa hA (by omega) hF (by omega)
  exact hnp (hasProjectivePlane_of_oa hq hE hOA)

end Can464.DSmall
