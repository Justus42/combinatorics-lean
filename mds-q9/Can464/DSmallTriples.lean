/-
Proof of `TriplesLemma` of `DSmallChallenge.lean` (Lemma `lem:triples` of
`docs/manuskript/r1_manuskript.tex`; building plan `versuche/lean-satz-d-bauplan.md`, L9).

Route: in a family covering every pair exactly once, every point lies on exactly `q + 1` blocks
(`Σ_{y ≠ x} λ(x, y) = q ρ(x)` with all `λ = 1`), so the excess `D` of the abstract parity lemma
(`Can464.K3Coupling.parityLemma`, already proved for stage A of K3) vanishes and the lemma gives
`q² − 1 ≤ 4q · T(X)`; for `q ≥ 3` this forces `T(X) ≥ ⌈q/4⌉`.
-/
module

public import Mathlib
public import Can464.DSmallChallenge
public import Can464.K3CouplingChallenge
public import Can464.K3CouplingParity

@[expose] public section

namespace Can464.DSmall

open Finset

section Exact

variable {P ι : Type} [Fintype P] [DecidableEq P] [Fintype ι]

omit [Fintype P] in
/-- Exactly one block through two distinct points: the pair degree is `1`. -/
theorem pairDeg_eq_one (B : ι → Finset P)
    (hex : ∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) {x y : P} (h : x ≠ y) :
    K3Coupling.pairDeg B x y = 1 := by
  obtain ⟨b, hb, hu⟩ := hex x y h
  unfold K3Coupling.pairDeg
  rw [card_eq_one]
  refine ⟨b, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hc => hu c hc, fun hc => hc ▸ hb⟩

/-- In an exact pair cover by blocks of size `q + 1` on `q² + q + 1` points (`q > 0`), every point
lies on exactly `q + 1` blocks. -/
theorem blockDegree_of_exact (q : ℕ) (hq : 0 < q) (B : ι → Finset P)
    (hP : Fintype.card P = q ^ 2 + q + 1) (hB : ∀ b, (B b).card = q + 1)
    (hex : ∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) (x : P) :
    K3Coupling.blockDegree B x = q + 1 := by
  have h := K3Coupling.sum_pairDeg_erase q B hB x
  rw [sum_congr rfl fun y hy => pairDeg_eq_one B hex (ne_of_mem_erase hy).symm] at h
  rw [sum_const, card_erase_of_mem (mem_univ x), card_univ, hP, smul_eq_mul, mul_one] at h
  have h' : q * (q + 1) = q * K3Coupling.blockDegree B x := by
    rw [← h]
    ring_nf
    omega
  exact (Nat.eq_of_mul_eq_mul_left hq h').symm

/-- The excess `D` of a transversal vanishes in an exact pair cover. -/
theorem transversalExcess_of_exact (q : ℕ) (hq : 0 < q) (B : ι → Finset P)
    (hP : Fintype.card P = q ^ 2 + q + 1) (hB : ∀ b, (B b).card = q + 1)
    (hex : ∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) (X : Finset P) :
    K3Coupling.transversalExcess q B X = 0 := by
  unfold K3Coupling.transversalExcess
  refine sum_eq_zero fun x _ => ?_
  rw [blockDegree_of_exact q hq B hP hB hex x]
  push_cast
  ring

end Exact

/-- **Lemma `triples`** (statement `TriplesLemma`). -/
theorem triplesLemma : TriplesLemma := by
  intro P ι _ _ _ q B X hodd hq3 hP hB hex hX
  have hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b := fun p p' h =>
    (hex p p' h).exists
  have h := K3Coupling.parityLemma.{0, 0} P ι q B X hodd hP hB hcov hX
  rw [transversalExcess_of_exact q (by omega) B hP hB hex X, mul_zero, add_zero] at h
  change (q : ℤ) ^ 2 - 1 ≤ 4 * (q : ℤ) * (transversalTriples B X : ℤ) at h
  unfold tripleL
  by_contra hlt
  have hlt := Nat.lt_of_not_le hlt
  have h4 : 4 * transversalTriples B X + 1 ≤ q := by omega
  have h4' : 4 * (transversalTriples B X : ℤ) + 1 ≤ q := by exact_mod_cast h4
  have hq : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  nlinarith

end Can464.DSmall
