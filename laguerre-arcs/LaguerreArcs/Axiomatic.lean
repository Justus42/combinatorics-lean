/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.SatzK

/-!
# From an axiomatic Laguerre plane with an arc to the orthogonal-array form

Let `L` be a Laguerre plane (axioms (L1)–(L4), `LaguerrePlane`) whose generators have `q` points,
and `A` a `(q + 1)`-arc of `L`. Number the points of `A` as `k 0, …, k q` and, on each generator
`G i` through `k i`, number the `q` points by `Fin q`. A circle `c` meets `G i` in exactly one
point (L3); its number is the `i`-th letter of the word of `c`. Then:

* the words of the circles form an orthogonal array of strength 3 and index 1 on the `q + 1`
  columns (`isOA_words`): three letters in three columns name three points on three different
  generators, which are pairwise non-parallel because the points of `A` are, so exactly one circle
  passes through them (L1);
* the word `K` with letters the numbers of the points `k i` agrees with the word of `c` exactly in
  the columns `i` with `k i ∈ c`, so in at most three columns (`isArc_words`).

So Satz K (`satz_k`) applies: `q ≤ 5` if `q` is odd (`no_arc_laguerrePlane_proof`).

Only the generators through the points of the arc are used, so the number of generators is never
counted. Of the axioms only (L1), (L3) and the fact that parallelism is an equivalence relation are
used, and of the order only that every generator has `q` points; (L2), (L4) and the finiteness of
the set of generators are part of the definition but not needed here.
-/

@[expose] public section

namespace LaguerreArcs

universe u

namespace LaguerrePlane

open Finset

variable {Point : Type u} (L : LaguerrePlane Point)

theorem par_refl (p : Point) : L.Par p p := L.par_equivalence.refl p

theorem mem_generator_self (p : Point) : p ∈ L.generator p := L.par_refl p

instance (p : Point) : Nonempty (L.generator p) := ⟨⟨p, L.mem_generator_self p⟩⟩

/-- The point where the set `c` meets the generator through `p` (chosen; for a circle it is the
unique point of (L3)). -/
noncomputable def foot (c : Set Point) (p : Point) : L.generator p :=
  Classical.epsilon fun r : L.generator p => (r : Point) ∈ c

/-- For a circle `c`, the foot on the generator through `p` is the point `r` of that generator
exactly if `r` lies on `c`. -/
theorem foot_eq_iff {c : Set Point} (hc : c ∈ L.circles) (p : Point) (r : L.generator p) :
    L.foot c p = r ↔ (r : Point) ∈ c := by
  obtain ⟨r0, ⟨hpr0, hr0c⟩, huniq⟩ := L.meets_generator c hc p
  have hfoot : ((L.foot c p : L.generator p) : Point) ∈ c :=
    Classical.epsilon_spec (p := fun r : L.generator p => (r : Point) ∈ c) ⟨⟨r0, hpr0⟩, hr0c⟩
  constructor
  · rintro rfl
    exact hfoot
  · intro hr
    apply Subtype.ext
    rw [huniq _ ⟨(L.foot c p).2, hfoot⟩, huniq _ ⟨r.2, hr⟩]

/-- Two points on the generators through two non-parallel points are not parallel. -/
theorem not_par_of_mem_generator {p p' r r' : Point} (hpp' : ¬ L.Par p p')
    (hr : r ∈ L.generator p) (hr' : r' ∈ L.generator p') : ¬ L.Par r r' := by
  intro h
  have e := L.par_equivalence
  exact hpp' (e.trans hr (e.trans h (e.symm hr')))

section Words

variable {q : ℕ} (k : Fin (q + 1) → Point) (e : ∀ i, L.generator (k i) ≃ Fin q)

/-- The word of the set `c`: its `i`-th letter is the number of the point where `c` meets the
generator through `k i`. -/
noncomputable def word (c : Set Point) : Fin (q + 1) → Fin q := fun i => e i (L.foot c (k i))

/-- The words of the circles. -/
noncomputable def words : Finset (Fin (q + 1) → Fin q) :=
  open Classical in univ.filter fun w => ∃ c ∈ L.circles, L.word k e c = w

variable {L k e}

theorem mem_words {w : Fin (q + 1) → Fin q} :
    w ∈ L.words k e ↔ ∃ c ∈ L.circles, L.word k e c = w := by
  classical
  simp [words]

theorem word_apply_eq_iff {c : Set Point} (hc : c ∈ L.circles) (i : Fin (q + 1))
    (r : L.generator (k i)) : L.word k e c i = e i r ↔ (r : Point) ∈ c := by
  rw [word, (e i).apply_eq_iff_eq, L.foot_eq_iff hc]

/-- The words of the circles form an orthogonal array of strength 3 and index 1, if the points
`k i` are pairwise non-parallel. -/
theorem isOA_words (hk : ∀ i j, i ≠ j → ¬ L.Par (k i) (k j)) : IsOA 3 (L.words k e) := by
  intro S hS a
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩ := card_eq_three.1 hS
  -- the point with number `a i` on the generator through `k i`
  set r : ∀ i, L.generator (k i) := fun i => (e i).symm (a i) with hr
  have hra : ∀ i, e i (r i) = a i := fun i => (e i).apply_symm_apply (a i)
  have hnp : ∀ i j, i ≠ j → ¬ L.Par (r i) (r j) := fun i j hij =>
    L.not_par_of_mem_generator (hk i j hij) (r i).2 (r j).2
  obtain ⟨c, ⟨hc, h₁, h₂, h₃⟩, huniq⟩ :=
    L.three_points (r i₁) (r i₂) (r i₃) (hnp _ _ h₁₂) (hnp _ _ h₁₃) (hnp _ _ h₂₃)
  refine ⟨L.word k e c, ⟨mem_words.2 ⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · intro j hj
    rw [← hra j, word_apply_eq_iff hc]
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  · rintro w ⟨hw, hwa⟩
    obtain ⟨c', hc', rfl⟩ := mem_words.1 hw
    have hon : ∀ j ∈ ({i₁, i₂, i₃} : Finset (Fin (q + 1))), (r j : Point) ∈ c' :=
      fun j hj => (word_apply_eq_iff hc' j (r j)).1 ((hwa j hj).trans (hra j).symm)
    rw [huniq c' ⟨hc', hon i₁ (by simp), hon i₂ (by simp), hon i₃ (by simp)⟩]

/-- The word of the arc agrees with the word of every circle in at most three columns. -/
theorem isArc_words {A : Set Point} (hkA : ∀ i, k i ∈ A) (hkinj : Function.Injective k)
    (hA : ∀ c ∈ L.circles, (c ∩ A).encard ≤ 3) :
    LaguerreArcs.IsArc (L.words k e) fun i => e i ⟨k i, L.mem_generator_self (k i)⟩ := by
  classical
  intro w hw
  obtain ⟨c, hc, rfl⟩ := mem_words.1 hw
  set F := univ.filter fun j => L.word k e c j = e j ⟨k j, L.mem_generator_self (k j)⟩
  have hsub : ((F.image k : Finset Point) : Set Point) ⊆ c ∩ A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨(word_apply_eq_iff hc j _).1 (mem_filter.1 hj).2, hkA j⟩
  have h1 := (Set.encard_le_encard hsub).trans (hA c hc)
  rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hkinj] at h1
  exact_mod_cast h1

end Words

/-- **Translation.** A Laguerre plane whose generators have `q` points and which has a
`(q + 1)`-arc gives an orthogonal array of strength 3 and index 1 on `q + 1` columns over `Fin q`
with a `(q + 1)`-arc in the sense of `IsArc`. -/
theorem exists_isOA_isArc {q : ℕ} (hq : ∀ p : Point, (L.generator p).encard = q)
    {A : Set Point} (hA : L.IsArc (q + 1) A) :
    ∃ C : Finset (Fin (q + 1) → Fin q), IsOA 3 C ∧ ∃ K, LaguerreArcs.IsArc C K := by
  obtain ⟨hAcard, hApar, hAcirc⟩ := hA
  -- number the points of the arc
  have hAfin : A.Finite := Set.finite_of_encard_eq_coe hAcard
  have : Finite A := hAfin.to_subtype
  have hAnat : Nat.card A = q + 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hAcard]; rfl
  set eA := Finite.equivFinOfCardEq hAnat
  set k : Fin (q + 1) → Point := fun i => (eA.symm i : Point)
  have hkA : ∀ i, k i ∈ A := fun i => (eA.symm i).2
  have hkinj : Function.Injective k := fun i j h => eA.symm.injective (Subtype.ext h)
  have hk : ∀ i j, i ≠ j → ¬ L.Par (k i) (k j) := fun i j hij =>
    hApar (hkA i) (hkA j) (hkinj.ne hij)
  -- number the points of each generator through a point of the arc
  have hG : ∀ i, Nat.card (L.generator (k i)) = q := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hq]; rfl
  have : ∀ i, Finite (L.generator (k i)) := fun i =>
    (Set.finite_of_encard_eq_coe (hq (k i))).to_subtype
  set e : ∀ i, L.generator (k i) ≃ Fin q := fun i => Finite.equivFinOfCardEq (hG i)
  exact ⟨L.words k e, isOA_words hk, _, isArc_words hkA hkinj hAcirc⟩

end LaguerrePlane

/-- **Satz K for Laguerre planes in the axiomatic sense.** -/
theorem no_arc_laguerrePlane_proof :
    ∀ (Point : Type u) (L : LaguerrePlane Point) (q : ℕ), L.IsFiniteOfOrder q → Odd q →
      ∀ A : Set Point, L.IsArc (q + 1) A → q ≤ 5 := by
  intro Point L q hL hodd A hA
  obtain ⟨C, hC, K, hK⟩ := L.exists_isOA_isArc hL.2 hA
  exact satz_k q hodd C hC K hK

end LaguerreArcs
