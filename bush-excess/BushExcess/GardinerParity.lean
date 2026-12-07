/-
Gardiner's odd-secant parity bound (the strengthened form of Lemma 2 of the manuscript), as formalised
by Rob Gardiner: for an indexed exact pair design of blocks of size `q + 1` on `q² + q + 1`
points, `q ≥ 3` odd, every set `A` of `q + 2` points satisfies
`q² − 1 ≤ (4q − 2) · #(collinear triples of A)` (theorem `parity_bound`).

Source: repository `renidrag/covering`, commit 5f6e50d699824ff72233d38e6250fb71915a5be6,
`lean/CoveringDesigns/ProjectiveLinkBounds/Parity.lean` (theorem `parity_bound`) and the
declarations it uses from
`lean/CoveringDesigns/Foundations/Intersecting.lean`, `lean/CoveringDesigns/Multicover/Basic.lean`,
`lean/CoveringDesigns/Multicover/Links.lean`, `lean/CoveringDesigns/Multicover/Counting.lean`,
`lean/CoveringDesigns/ExactDesign/Basic.lean`, `lean/CoveringDesigns/ExactDesign/Counting.lean`,
`lean/CoveringDesigns/ProjectiveLinkBounds/Arithmetic.lean`,
`lean/CoveringDesigns/ProjectiveLinkBounds/Incidence.lean`.
Each block below names its source file and lines (paths relative to `lean/`); the lines are
copied verbatim.

Changes against the source (the same kind as in `Can464/DSmallFurediSane.lean`):
* all declarations moved from `CoveringDesigns` and `CoveringDesigns.ProjectiveLinkBounds` into
  `BushExcess.GardinerParity`, keeping the sub-namespaces `Multicover`, `ExactDesign`, `Internal`;
* only the declarations needed for `parity_bound` are copied (not `collinear_lower_bound`);
* imports replaced by `Mathlib` only (module system of Lean 4.35.0);
* `open`, `universe` and `variable` lines repeated where a copied block needs them, each source
  file's block in its own `section`; `open Finset Internal` of `Parity.lean` reduced to
  `open Internal`, `Finset` is already open.

This file is independent of `Can464/DSmallFurediSane.lean` (which copies other declarations of
the same source into another namespace); the overlapping definitions are repeated here.

The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Rob Gardiner

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib

@[expose] public section

namespace BushExcess.GardinerParity

open Finset

-- Source: CoveringDesigns/Foundations/Intersecting.lean (lines 15-24)
/-- The number of occurrences containing a point. The indexing map need not
be injective, so equal sets at different indices remain separate occurrences. -/
def indexedDegree {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (a : α) : ℕ :=
  (univ.filter fun i => a ∈ S i).card

/-- The number of indexed members containing a given finite subset. -/
def indexedSubsetDegree {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (T : Finset α) : ℕ :=
  (univ.filter fun i => T ⊆ S i).card

-- Source: CoveringDesigns/Foundations/Intersecting.lean (lines 71-93)
private theorem pairSubsetFilter {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (r : ℕ) :
    ((univ : Finset α).powersetCard r).filter (fun T => T ⊆ B) =
      B.powersetCard r := by
  ext T
  simp [mem_powersetCard, and_comm]

/-- Count an indexed member together with one of its `r`-element subsets. -/
theorem indexedSubsetDegree_sum {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (S : ι → Finset α) (r : ℕ) :
    (∑ T ∈ (univ : Finset α).powersetCard r, indexedSubsetDegree S T) =
      ∑ i, ((S i).card).choose r := by
  classical
  calc
    _ = ∑ T ∈ (univ : Finset α).powersetCard r,
        ∑ i, if T ⊆ S i then 1 else 0 := by
      simp only [indexedSubsetDegree, card_eq_sum_ones, sum_filter]
    _ = ∑ i, ∑ T ∈ (univ : Finset α).powersetCard r,
        if T ⊆ S i then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, ← card_eq_sum_ones, pairSubsetFilter, card_powersetCard]

namespace Multicover

section
-- Source: CoveringDesigns/Multicover/Basic.lean (lines 8-12)
universe u v w
variable {α : Type u} {ι : Type v} {κ : Type w}

/-- Each occurrence has the prescribed size. No injectivity is required. -/
def Uniform (B : ι → Finset α) (k : ℕ) : Prop := ∀ i, (B i).card = k

-- Source: CoveringDesigns/Multicover/Basic.lean (lines 21-25)
variable [Fintype ι] [DecidableEq α]

theorem subsetDegree_eq_card (B : ι → Finset α) (X : Finset α) :
    indexedSubsetDegree B X = Fintype.card {i // X ⊆ B i} := by
  simp [indexedSubsetDegree, Fintype.card_subtype]

-- Source: CoveringDesigns/Multicover/Basic.lean (lines 31-33)
@[simp] theorem subsetDegree_singleton (B : ι → Finset α) (p : α) :
    indexedSubsetDegree B {p} = indexedDegree B p := by
  simp [indexedSubsetDegree, indexedDegree]
end

section
-- Source: CoveringDesigns/Multicover/Links.lean (lines 8-24)
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]

def subsetLink (B : ι → Finset α) (X : Finset α) :
    {i // X ⊆ B i} → Finset {p : α // p ∉ X} :=
  fun i => (B i.val).subtype (· ∉ X)

theorem subsetLink_card [Fintype ι] (B : ι → Finset α) (X : Finset α) :
    Fintype.card {i // X ⊆ B i} = indexedSubsetDegree B X :=
  (subsetDegree_eq_card B X).symm

theorem subsetLink_uniform {B : ι → Finset α} {k : ℕ} (h : Uniform B k)
    (X : Finset α) : Uniform (subsetLink B X) (k - X.card) := by
  intro i
  rw [subsetLink, card_subtype]
  have he : (B i.val).filter (· ∉ X) = B i.val \ X := by ext p; simp
  rw [he, card_sdiff_of_subset i.property, h]

-- Source: CoveringDesigns/Multicover/Links.lean (lines 26-44)
/-- The exact residual multiplicity, including repeated blocks and empty subsets. -/
theorem subsetLink_multiplicity [Fintype ι] (B : ι → Finset α) (X : Finset α)
    (T : Finset {p : α // p ∉ X}) :
    indexedSubsetDegree (subsetLink B X) T =
      indexedSubsetDegree B (X ∪ T.map (Function.Embedding.subtype _)) := by
  rw [subsetDegree_eq_card, subsetDegree_eq_card]
  apply Fintype.card_congr
  refine
    { toFun := fun i => ⟨i.val.val, ?_⟩
      invFun := fun i => ⟨⟨i.val, ?_⟩, ?_⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }
  · apply union_subset i.val.property
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact mem_subtype.mp (i.property hq)
  · exact fun p hp => i.property (mem_union_left _ hp)
  · intro p hp
    exact mem_subtype.mpr (i.property (mem_union_right _ (mem_map.mpr ⟨p, hp, rfl⟩)))

-- Source: CoveringDesigns/Multicover/Links.lean (lines 60-62)
theorem subset_complement_card [Fintype α] (X : Finset α) :
    Fintype.card {p : α // p ∉ X} = Fintype.card α - X.card := by
  simp [Fintype.card_subtype_compl]
end

section
-- Source: CoveringDesigns/Multicover/Counting.lean (lines 9-10, 23-29)
universe u v
variable {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Fintype ι]

theorem subsetDegree_sum_of_uniform {B : ι → Finset α} {k : ℕ}
    (h : Uniform B k) (r : ℕ) :
    (∑ X ∈ (univ : Finset α).powersetCard r, indexedSubsetDegree B X) =
      k.choose r * Fintype.card ι := by
  rw [indexedSubsetDegree_sum]
  rw [sum_const_nat (fun i _ => congrArg (fun n => n.choose r) (h i)),
    card_univ, Nat.mul_comm]
end

end Multicover

namespace ExactDesign

section
-- Source: CoveringDesigns/ExactDesign/Basic.lean (lines 7-12, 18-31)
universe u w
variable {α : Type u} {ι : Type w} [DecidableEq α] [Fintype ι]

/-- Uniform indexed blocks with exactly `lam` occurrences through each t-subset. -/
def IsDesign (B : ι → Finset α) (k t lam : ℕ) : Prop :=
  Multicover.Uniform B k ∧ ∀ X : Finset α, X.card=t → indexedSubsetDegree B X=lam

/-- Exact links retain the original occurrence subtype, including strength zero. -/
theorem IsDesign.subsetLink {B : ι → Finset α} {k t lam : ℕ}
    (h : IsDesign B k t lam) (X : Finset α) (hx : X.card ≤ t) :
    IsDesign (Multicover.subsetLink B X) (k-X.card) (t-X.card) lam := by
  refine ⟨Multicover.subsetLink_uniform h.1 X, ?_⟩
  intro T ht
  rw [Multicover.subsetLink_multiplicity]
  apply h.2
  have hd : Disjoint X (T.map (Function.Embedding.subtype _)) := by
    apply disjoint_left.mpr
    intro p hp hpm
    obtain ⟨q, _, rfl⟩ := mem_map.mp hpm
    exact q.property hp
  rw [card_union_of_disjoint hd, card_map, ht, Nat.add_sub_of_le hx]
end

section
-- Source: CoveringDesigns/ExactDesign/Counting.lean (lines 9-25)
universe u w
variable {α : Type u} {ι : Type w} [Fintype α] [DecidableEq α] [Fintype ι]

theorem IsDesign.total_count {B : ι → Finset α} {k t lam : ℕ}
    (h : IsDesign B k t lam) :
    k.choose t*Fintype.card ι=lam*(Fintype.card α).choose t := by
  rw [← Multicover.subsetDegree_sum_of_uniform h.1]
  rw [sum_const_nat (fun X hx => h.2 X (mem_powersetCard.mp hx).2), card_powersetCard,
    card_univ, Nat.mul_comm]

/-- Double count a containing occurrence and a t-subset through X inside it. -/
theorem IsDesign.residual_count {B : ι → Finset α} {k t lam i : ℕ}
    (h : IsDesign B k t lam) (hi : i ≤ t) {X : Finset α} (hx : X.card=i) :
    (k-i).choose (t-i)*indexedSubsetDegree B X =
      lam*(Fintype.card α-i).choose (t-i) := by
  have he := (h.subsetLink X (by omega)).total_count
  simpa only [Multicover.subsetLink_card, Multicover.subset_complement_card, hx] using he
end

end ExactDesign

-- Source: CoveringDesigns/ProjectiveLinkBounds/Arithmetic.lean (lines 11)
def pointCount (q : ℕ) : ℕ := q^2 + q + 1

namespace Internal

-- Source: CoveringDesigns/ProjectiveLinkBounds/Arithmetic.lean (lines 22-43)
theorem choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ)-1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 2
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  by_cases hm : m = 0
  · subst m; norm_num
  · have hs : 1 ≤ m := by omega
    have hh := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub hs] at hh
    nlinarith

theorem choose_three_int (m : ℕ) :
    6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ)-1) * ((m : ℤ)-2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  by_cases hm : m < 2
  · interval_cases m <;> norm_num [Nat.choose]
  · have h1 : 1 ≤ m := by omega
    have h2 : 2 ≤ m := by omega
    have hh := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hh
    nlinarith

section
-- Source: CoveringDesigns/ProjectiveLinkBounds/Incidence.lean (lines 11-17)
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α] [Fintype ι]

theorem multiplicity_mono (B : ι → Finset α) {S T : Finset α} (h : S ⊆ T) :
    indexedSubsetDegree B T ≤ indexedSubsetDegree B S := by
  apply card_le_card
  exact fun i hi => mem_filter.mpr ⟨mem_univ i, h.trans (mem_filter.mp hi).2⟩

-- Source: CoveringDesigns/ProjectiveLinkBounds/Incidence.lean (lines 36-62)
/-- Restricted subset incidence: repetitions are counted at their indices. -/
theorem trace_count (B : ι → Finset α) (S : Finset α) (r : ℕ) :
    (∑ T ∈ S.powersetCard r, indexedSubsetDegree B T) =
      ∑ i, ((B i ∩ S).card).choose r := by
  classical
  simp only [indexedSubsetDegree, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
  rw [← sum_filter, ← card_eq_sum_ones, ← card_powersetCard]
  congr 1
  ext T
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

theorem intersection_sum (B : ι → Finset α) (S : Finset α) :
    (∑ i, (B i ∩ S).card) = ∑ x ∈ S, indexedDegree B x := by
  classical
  simp only [indexedDegree, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext x
  simp [and_comm]

-- Source: CoveringDesigns/ProjectiveLinkBounds/Incidence.lean (lines 72-99)
/-- Passing to a subtype removes exactly the excluded indices, not their images. -/
theorem restrict_multiplicity (B : ι → Finset α) (p : ι → Prop) [DecidablePred p]
    [Fintype {i // p i}]
    (T : Finset α) :
    indexedSubsetDegree (fun i : {i // p i} => B i) T =
      (univ.filter (fun i => p i ∧ T ⊆ B i)).card := by
  classical
  unfold indexedSubsetDegree
  have he : (univ.filter (fun i : {i // p i} => T ⊆ B i)) =
      (univ.filter (fun i => T ⊆ B i)).subtype p := by
    ext i
    simp
  rw [he, card_subtype]
  congr 1
  ext i
  simp [and_comm]

theorem degree_through_point (B : ι → Finset α) (p x : α) :
    indexedDegree (fun i : {i // p ∈ B i} => B i) x =
      indexedSubsetDegree B {p,x} := by
  classical
  rw [← Multicover.subsetDegree_singleton, restrict_multiplicity]
  unfold indexedSubsetDegree
  congr 1
  ext i
  simp [insert_subset_iff, singleton_subset_iff]

variable [Fintype α]

-- Source: CoveringDesigns/ProjectiveLinkBounds/Incidence.lean (lines 168-174)
theorem exact_point_count {L : ι → Finset α} {q : ℕ} (hq : 1 ≤ q)
    (hv : Fintype.card α = pointCount q) (hL : ExactDesign.IsDesign L (q+1) 2 1)
    (x : α) : indexedDegree L x = q+1 := by
  have h := hL.residual_count (i := 1) (by omega) (X := {x}) (by simp)
  simp only [hv, pointCount, Nat.add_sub_cancel, Nat.choose_one_right,
    Nat.reduceSub, one_mul, Multicover.subsetDegree_singleton] at h
  nlinarith

-- Source: CoveringDesigns/ProjectiveLinkBounds/Incidence.lean (lines 183-188)
omit [Fintype α] in
theorem exact_multiplicity_le_one {L : ι → Finset α} {q : ℕ}
    (hL : ExactDesign.IsDesign L (q+1) 2 1) {T : Finset α} (hT : 2 ≤ T.card) :
    indexedSubsetDegree L T ≤ 1 := by
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq hT
  exact (multiplicity_mono L hP).trans (hL.2 P hc).le
end

end Internal

section
-- Source: CoveringDesigns/ProjectiveLinkBounds/Parity.lean (lines 6-8, 10-135;
-- line 6 `open Finset Internal` reduced to `open Internal`, `Finset` is already open)
open Internal
universe u v
variable {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Fintype ι]

def collinearTriples (L : ι → Finset α) (A : Finset α) : Finset (Finset α) :=
  (A.powersetCard 3).filter (fun T => 0 < indexedSubsetDegree L T)

theorem collinear_count {L : ι → Finset α} {q : ℕ}
    (hL : ExactDesign.IsDesign L (q+1) 2 1) (A : Finset α) :
    (collinearTriples L A).card = ∑ i, ((L i ∩ A).card).choose 3 := by
  rw [← trace_count, collinearTriples, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro T hT
  have hm := exact_multiplicity_le_one hL (T := T)
    (by have := (mem_powersetCard.mp hT).2; omega)
  split_ifs <;> omega

private theorem outside_odd_secant {L : ι → Finset α} {q : ℕ}
    (ho : Odd q) (hL : ExactDesign.IsDesign L (q+1) 2 1)
    {A : Finset α} (hA : A.card = q+2) {y : α} (hy : y ∉ A) :
    ∃ i, y ∈ L i ∧ Odd (L i ∩ A).card := by
  classical
  by_contra hn
  have heven (i : {i // y ∈ L i}) : 2 ∣ (L i.val ∩ A).card := by
    apply Even.two_dvd
    apply Nat.not_odd_iff_even.mp
    exact fun h => hn ⟨i.val,i.property,h⟩
  let D := fun i : {i // y ∈ L i} => L i.val
  have hs : (∑ i, (D i ∩ A).card) = q+2 := by
    rw [intersection_sum]
    have hd (x : α) (hx : x ∈ A) : indexedDegree D x = 1 := by
      rw [degree_through_point]
      exact hL.2 _ (by simp [show y ≠ x from fun h => hy (h ▸ hx)])
    rw [sum_const_nat hd]
    simp [hA]
  have hdiv : 2 ∣ ∑ i, (D i ∩ A).card := dvd_sum (fun i _ => heven i)
  rw [hs] at hdiv
  rcases hdiv with ⟨s,hs⟩
  rcases ho with ⟨r,hr⟩
  omega

private theorem outside_charge {L : ι → Finset α} {q : ℕ}
    (ho : Odd q) (hv : Fintype.card α = pointCount q)
    (hL : ExactDesign.IsDesign L (q+1) 2 1)
    {A : Finset α} (hA : A.card = q+2) :
    q^2-1 ≤ ∑ i, if Odd (L i ∩ A).card then q+1-(L i ∩ A).card else 0 := by
  classical
  let U := (univ : Finset α) \ A
  have hl (y : α) (hy : y ∈ U) :
      1 ≤ (univ.filter (fun i => y ∈ L i ∧ Odd (L i ∩ A).card)).card := by
    obtain ⟨i,hi,ho⟩ := outside_odd_secant ho hL hA (mem_sdiff.mp hy).2
    exact card_pos.mpr ⟨i, by simp [hi,ho]⟩
  have hs := sum_le_sum hl
  have he : (∑ y ∈ U, (univ.filter (fun i => y ∈ L i ∧ Odd (L i ∩ A).card)).card) =
      ∑ i, if Odd (L i ∩ A).card then q+1-(L i ∩ A).card else 0 := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
    apply sum_congr rfl
    intro i _
    by_cases hi : Odd (L i ∩ A).card
    · simp only [hi, and_true, if_true]
      rw [← sum_filter, ← card_eq_sum_ones]
      have hf : U.filter (fun y => y ∈ L i) = L i \ A := by
        ext y; simp [U]; tauto
      rw [hf, card_sdiff, hL.1 i, inter_comm A (L i)]
    · simp [hi]
  rw [he] at hs
  have hc : U.card = q^2-1 := by
    change ((univ : Finset α) \ A).card = q^2-1
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hv, hA]
    unfold pointCount
    omega
  simpa [hc] using hs

private theorem secant_coefficient {q i : ℕ} (hq : 3 ≤ q) (hi : i ≤ q+1) :
    (q : ℤ)*i*((i : ℤ)-2) +
      (if Odd i then (q+1-i : ℕ) else 0 : ℕ) ≤
        (4*(q : ℤ)-2)*(i.choose 3 : ℤ) := by
  by_cases hs : i < 3
  · interval_cases i <;> norm_num [Nat.choose, Nat.odd_iff, show q+1-1=q by omega]
  · have hi3 : (3 : ℤ) ≤ i := by omega
    have hq3 : (3 : ℤ) ≤ q := by omega
    have ho : (if Odd i then (q+1-i : ℕ) else 0 : ℕ) ≤ q+1-i := by
      split_ifs <;> omega
    have ho' : ((if Odd i then (q+1-i : ℕ) else 0 : ℕ) : ℤ) ≤
        (q : ℤ)+1-i := by exact_mod_cast ho
    have hc := choose_three_int i
    have hqc := congrArg (fun z : ℤ => (2*(q : ℤ)-1)*z) hc
    have hf : 0 ≤ ((i : ℤ)-1)*((i : ℤ)-3)*((2*(q : ℤ)-1)*i-q-1) := by
      apply mul_nonneg (mul_nonneg (by omega) (by omega))
      nlinarith
    nlinarith

/-- The outside-point odd-secant count in an arbitrary indexed exact pair design. -/
theorem parity_bound {q : ℕ} (hq : 3 ≤ q) (ho : Odd q)
    {L : ι → Finset α} (hv : Fintype.card α = pointCount q)
    (hL : ExactDesign.IsDesign L (q+1) 2 1) {A : Finset α} (hA : A.card = q+2) :
    q^2-1 ≤ (4*q-2)*(collinearTriples L A).card := by
  classical
  have hp : (∑ i, ((L i ∩ A).card).choose 2) = (q+2).choose 2 := by
    rw [← trace_count, sum_const_nat (fun P hP => hL.2 P (mem_powersetCard.mp hP).2)]
    simp [hA]
  have hx : (∑ i, (L i ∩ A).card) = (q+2)*(q+1) := by
    rw [intersection_sum, sum_const_nat (fun x _ => exact_point_count (by omega) hv hL x)]
    simp [hA]
  have hz : (∑ i, ((L i ∩ A).card : ℤ)*((L i ∩ A).card-2)) = 0 := by
    calc
      _ = ∑ i, (2*(((L i ∩ A).card).choose 2 : ℤ) - (L i ∩ A).card) := by
        apply sum_congr rfl
        intro i _
        nlinarith [choose_two_int (L i ∩ A).card]
      _ = 2*(∑ i, ((L i ∩ A).card).choose 2 : ℕ) - (∑ i, (L i ∩ A).card : ℕ) := by
        simp [sum_sub_distrib, mul_sum]
      _ = 0 := by
        rw [hp,hx]
        have hc := choose_two_int (q+2)
        push_cast at hc ⊢
        nlinarith
  have hc := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    secant_coefficient hq (show (L i ∩ A).card ≤ q+1 by
      simpa [hL.1 i] using card_le_card (inter_subset_left (s₁ := L i) (s₂ := A))))
  have hout := outside_charge ho hv hL hA
  have he : (∑ i, (q : ℤ)*(L i ∩ A).card*((L i ∩ A).card-2)) = 0 := by
    simpa only [mul_assoc, ← mul_sum, hz, mul_zero] using congrArg (fun z : ℤ => q*z) hz
  rw [sum_add_distrib, he, zero_add, ← mul_sum] at hc
  rw [collinear_count hL]
  zify [show 1 ≤ q^2 by nlinarith, show 2 ≤ 4*q by omega] at hout ⊢
  push_cast at hc
  exact hout.trans hc
end

end BushExcess.GardinerParity
