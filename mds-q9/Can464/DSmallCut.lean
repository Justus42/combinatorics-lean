/-
Glieder L1–L7 of the building plan `versuche/lean-satz-d-bauplan.md` for Theorem D
(`docs/manuskript/r1_manuskript.tex`, proof of Theorem D, first paragraph): a symbol cut of
column `0` with `q²` or `q² + 1` rows, the block family of that cut (from `K3CouplingChain.lean`),
and the extraction of `q²` rows forming an index-one strength-two orthogonal array on the other
`q + 1` columns. In the case of `q² + 1` rows the extraction uses a duplicate row if there is one,
and otherwise the hypothesis `FurediOutstanding q`.
-/
module

public import Mathlib
public import Can464.DSmallChallenge
public import Can464.K3CouplingChallenge
public import Can464.K3CouplingChain

@[expose] public section

namespace Can464.DSmall

open Finset

variable {N q : ℕ} {A : Fin N → Fin (q + 2) → Fin q}

/-- `E` is an index-one orthogonal array of strength two on the columns `i.succ`,
`i : Fin (q + 1)`: every pair of symbols appears exactly once in every pair of these columns. -/
def IsOAE (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) : Prop :=
  ∀ i i' : Fin (q + 1), i ≠ i' → ∀ a b : Fin q,
    ∃! e, e ∈ E ∧ A e i.succ = a ∧ A e i'.succ = b

/-- The rows of the cut `0 = σ`. -/
def cutRows (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) : Finset (Fin N) :=
  univ.filter fun s => A s 0 = σ

theorem card_cutRows (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) :
    (cutRows A σ).card = K3Coupling.colCount A 0 σ := rfl

/-! ### L1, L2: column sums and a small cut -/

/-- `Σ_σ n_0(σ) = N`. -/
theorem sum_colCount (A : Fin N → Fin (q + 2) → Fin q) (c : Fin (q + 2)) :
    ∑ σ, K3Coupling.colCount A c σ = N := by
  unfold K3Coupling.colCount
  rw [← card_eq_sum_card_fiberwise (f := fun s => A s c) (t := univ) (by simp), card_univ,
    Fintype.card_fin]

theorem cube_le (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q) : q ^ 3 ≤ N := by
  have h : ∑ _σ : Fin q, q ^ 2 ≤ ∑ σ, K3Coupling.colCount A 0 σ :=
    sum_le_sum fun σ _ => K3Coupling.sq_le_colCount hA (by omega) 0 σ
  rw [sum_colCount, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  calc q ^ 3 = q * q ^ 2 := by ring
    _ ≤ N := h

/-- **L2**: if `N < q³ + 2q`, some cut of column `0` has `q²` or `q² + 1` rows. -/
theorem exists_small_cut (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q)
    (hN : N < q ^ 3 + 2 * q) :
    ∃ σ, K3Coupling.colCount A 0 σ = q ^ 2 ∨ K3Coupling.colCount A 0 σ = q ^ 2 + 1 := by
  by_contra hc
  simp only [not_exists, not_or] at hc
  have h : ∑ _σ : Fin q, (q ^ 2 + 2) ≤ ∑ σ, K3Coupling.colCount A 0 σ := by
    refine sum_le_sum fun σ _ => ?_
    have := K3Coupling.sq_le_colCount hA (by omega) 0 σ
    have := hc σ
    omega
  rw [sum_colCount, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have : q * (q ^ 2 + 2) = q ^ 3 + 2 * q := by ring
  omega

/-- **L2**, Füredi-free case: if `N < q³ + q`, some cut of column `0` has exactly `q²` rows. -/
theorem exists_exact_cut (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q)
    (hN : N < q ^ 3 + q) : ∃ σ, K3Coupling.colCount A 0 σ = q ^ 2 := by
  by_contra hc
  simp only [not_exists] at hc
  have h : ∑ _σ : Fin q, (q ^ 2 + 1) ≤ ∑ σ, K3Coupling.colCount A 0 σ := by
    refine sum_le_sum fun σ _ => ?_
    have := K3Coupling.sq_le_colCount hA (by omega) 0 σ
    have := hc σ
    omega
  rw [sum_colCount, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have : q * (q ^ 2 + 1) = q ^ 3 + q := by ring
  omega

/-! ### L7: covering with `q²` rows is exact -/

/-- `q²` rows covering every symbol pair in every pair of the columns `i.succ` form an index-one
orthogonal array. -/
theorem isOAE_of_cover (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N))
    (hE : E.card = q ^ 2)
    (hcov : ∀ i i' : Fin (q + 1), i ≠ i' → ∀ a b : Fin q,
      ∃ e ∈ E, A e i.succ = a ∧ A e i'.succ = b) : IsOAE A E := by
  intro i i' hii a b
  obtain ⟨e, he, hea, heb⟩ := hcov i i' hii a b
  refine ⟨e, ⟨he, hea, heb⟩, ?_⟩
  rintro e' ⟨he', hea', heb'⟩
  let f : Fin N → Fin q × Fin q := fun s => (A s i.succ, A s i'.succ)
  have himg : E.image f = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs, h1, h2⟩ := hcov i i' hii x.1 x.2
    exact mem_image.mpr ⟨s, hs, Prod.ext h1 h2⟩
  have hcard : (E.image f).card = E.card := by
    rw [himg, hE, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hinj := card_image_iff.mp hcard
  exact hinj he' he (Prod.ext (hea'.trans hea.symm) (heb'.trans heb.symm))

/-! ### L3–L6: extraction of the orthogonal array from a small cut -/

/-- Every cell of two columns `≠ 0` is covered by a row of the cut (strength 3 with column `0`). -/
theorem cut_cell (hA : IsCoveringArray N 3 (q + 2) q A) (σ : Fin q) {i i' : Fin (q + 1)}
    (hii : i ≠ i') (a b : Fin q) :
    ∃ s ∈ cutRows A σ, A s i.succ = a ∧ A s i'.succ = b := by
  have h01 : (0 : Fin (q + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have h02 : (0 : Fin (q + 2)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
  have h12 : i.succ ≠ i'.succ := fun e => hii (Fin.succ_injective _ e)
  obtain ⟨s, hs0, hs1, hs2⟩ := K3Coupling.exists_row3 hA h01 h02 h12 σ a b
  exact ⟨s, by simp [cutRows, hs0], hs1, hs2⟩

/-- **Exact cut**: a cut with `q²` rows is an index-one orthogonal array on the other columns. -/
theorem isOAE_exact_cut (hA : IsCoveringArray N 3 (q + 2) q A) (σ : Fin q)
    (hσ : K3Coupling.colCount A 0 σ = q ^ 2) : IsOAE A (cutRows A σ) :=
  isOAE_of_cover A _ hσ fun _ _ hii a b => cut_cell hA σ hii a b

/-- If some row `s₀` of a cut with `q² + 1` rows is dispensable (every cell of two columns `≠ 0`
is covered by another cut row), the other rows form an index-one orthogonal array. -/
theorem isOAE_erase (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q)
    (hσ : K3Coupling.colCount A 0 σ = q ^ 2 + 1) (s₀ : Fin N) (hs₀ : s₀ ∈ cutRows A σ)
    (hcov : ∀ i i' : Fin (q + 1), i ≠ i' → ∀ a b : Fin q,
      ∃ s ∈ cutRows A σ, s ≠ s₀ ∧ A s i.succ = a ∧ A s i'.succ = b) :
    ((cutRows A σ).erase s₀).card = q ^ 2 ∧ IsOAE A ((cutRows A σ).erase s₀) := by
  have hcard : ((cutRows A σ).erase s₀).card = q ^ 2 := by
    rw [card_erase_of_mem hs₀, card_cutRows, hσ]
    rfl
  refine ⟨hcard, isOAE_of_cover A _ hcard fun i i' hii a b => ?_⟩
  obtain ⟨s, hs, hne, h1, h2⟩ := hcov i i' hii a b
  exact ⟨s, mem_erase.mpr ⟨hne, hs⟩, h1, h2⟩

theorem card_Idx (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) :
    Fintype.card (K3Coupling.Idx A σ) = K3Coupling.colCount A 0 σ + (q + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
  rfl

theorem axisBlock_injective : Function.Injective (K3Coupling.axisBlock (q := q)) := by
  intro i j h
  have hq : ∀ a : Fin q, (some (i, a) : K3Coupling.Pt q) ∈ K3Coupling.axisBlock j := fun a => by
    rw [← h]
    exact (K3Coupling.some_mem_axisBlock i i a).mpr rfl
  by_contra hij
  -- `axisBlock` determines its index through `∞` only if `q > 0`; otherwise compare cardinalities
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0
    exact hij (Fin.ext (by omega))
  · exact hij ((K3Coupling.some_mem_axisBlock j i ⟨0, hqpos⟩).mp (hq ⟨0, hqpos⟩))

/-- **L4–L6**: a cut with `q² + 1` rows has a dispensable row: a duplicate row of the cut if there
is one, otherwise the row block that Füredi's theorem leaves out (it is not an axis block, since an
axis block is the only block through `∞` and a point of its axis). -/
theorem exists_dispensable (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q)
    (hF : FurediOutstanding q) (σ : Fin q) (hσ : K3Coupling.colCount A 0 σ = q ^ 2 + 1) :
    ∃ s₀ ∈ cutRows A σ, ∀ i i' : Fin (q + 1), i ≠ i' → ∀ a b : Fin q,
      ∃ s ∈ cutRows A σ, s ≠ s₀ ∧ A s i.succ = a ∧ A s i'.succ = b := by
  by_cases hinj : Function.Injective (K3Coupling.cutBlocks A σ)
  · obtain ⟨b₀, hb₀⟩ := hF (K3Coupling.Pt q) (K3Coupling.Idx A σ) (K3Coupling.cutBlocks A σ)
      (K3Coupling.card_Pt q) (by rw [card_Idx, hσ]; ring) (K3Coupling.card_cutBlocks A σ) hinj
      (fun p p' h => K3Coupling.cut_cover hA σ p p' h)
    have a₀ : Fin q := ⟨0, hq⟩
    rcases b₀ with s₀ | i₀
    · refine ⟨s₀.1, by simp [cutRows, s₀.2], fun i i' hii a b => ?_⟩
      have hne : (some (i, a) : K3Coupling.Pt q) ≠ some (i', b) := by
        simp [hii]
      obtain ⟨c, ⟨hc, h1, h2⟩, -⟩ := hb₀ _ _ hne
      rcases c with s | j
      · refine ⟨s.1, by simp [cutRows, s.2], fun e => hc (congrArg Sum.inl (Subtype.ext e)), ?_, ?_⟩
        · exact (K3Coupling.some_mem_rowBlock A s.1 i a).mp h1
        · exact (K3Coupling.some_mem_rowBlock A s.1 i' b).mp h2
      · have e1 := (K3Coupling.some_mem_axisBlock j i a).mp h1
        have e2 := (K3Coupling.some_mem_axisBlock j i' b).mp h2
        exact absurd (e1.trans e2.symm) hii
    · exfalso
      have hne : (none : K3Coupling.Pt q) ≠ some (i₀, a₀) := by simp
      obtain ⟨c, ⟨hc, h1, h2⟩, -⟩ := hb₀ _ _ hne
      rcases c with s | j
      · exact K3Coupling.none_notMem_rowBlock A s.1 h1
      · have := (K3Coupling.some_mem_axisBlock j i₀ a₀).mp h2
        exact hc (by rw [this])
  · -- a duplicate block: two different cut rows with the same trace on the columns `≠ 0`
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨b₁, b₂, heq, hne⟩ := hinj
    have hrow : ∃ s s' : Fin N, s ∈ cutRows A σ ∧ s' ∈ cutRows A σ ∧ s ≠ s' ∧
        ∀ i : Fin (q + 1), A s i.succ = A s' i.succ := by
      rcases b₁ with s | i <;> rcases b₂ with s' | j
      · refine ⟨s.1, s'.1, by simp [cutRows, s.2], by simp [cutRows, s'.2],
          fun e => hne (congrArg Sum.inl (Subtype.ext e)), fun i => ?_⟩
        have h1 : (some (i, A s.1 i.succ) : K3Coupling.Pt q) ∈ K3Coupling.cutBlocks A σ (.inl s) :=
          (K3Coupling.some_mem_rowBlock A s.1 i _).mpr rfl
        rw [heq] at h1
        exact ((K3Coupling.some_mem_rowBlock A s'.1 i _).mp h1).symm
      · exfalso
        have h1 := K3Coupling.none_mem_axisBlock (q := q) j
        change (none : K3Coupling.Pt q) ∈ K3Coupling.cutBlocks A σ (.inr j) at h1
        rw [← heq] at h1
        exact K3Coupling.none_notMem_rowBlock A s.1 h1
      · exfalso
        have h1 := K3Coupling.none_mem_axisBlock (q := q) i
        change (none : K3Coupling.Pt q) ∈ K3Coupling.cutBlocks A σ (.inr i) at h1
        rw [heq] at h1
        exact K3Coupling.none_notMem_rowBlock A s'.1 h1
      · exact absurd (congrArg Sum.inr (axisBlock_injective heq)) hne
    obtain ⟨s, s', hs, hs', hss', hagree⟩ := hrow
    refine ⟨s, hs, fun i i' hii a b => ?_⟩
    obtain ⟨t, ht, h1, h2⟩ := cut_cell hA σ hii a b
    by_cases hts : t = s
    · subst hts
      exact ⟨s', hs', Ne.symm hss', (hagree i).symm.trans h1, (hagree i').symm.trans h2⟩
    · exact ⟨t, ht, hts, h1, h2⟩

/-- **L2–L7 with Füredi**: if `N < q³ + 2q`, there are `q²` rows forming an index-one orthogonal
array on the columns `≠ 0`. -/
theorem exists_oa (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q)
    (hF : FurediOutstanding q) (hN : N < q ^ 3 + 2 * q) :
    ∃ E : Finset (Fin N), E.card = q ^ 2 ∧ IsOAE A E := by
  obtain ⟨σ, hσ | hσ⟩ := exists_small_cut hA hq hN
  · exact ⟨cutRows A σ, hσ, isOAE_exact_cut hA σ hσ⟩
  · obtain ⟨s₀, hs₀, hcov⟩ := exists_dispensable hA hq hF σ hσ
    exact ⟨_, isOAE_erase A σ hσ s₀ hs₀ hcov⟩

/-- **L2, L7 without Füredi**: if `N < q³ + q`, there are `q²` rows forming an index-one
orthogonal array on the columns `≠ 0`. -/
theorem exists_oa_free (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q)
    (hN : N < q ^ 3 + q) :
    ∃ E : Finset (Fin N), E.card = q ^ 2 ∧ IsOAE A E := by
  obtain ⟨σ, hσ⟩ := exists_exact_cut hA hq hN
  exact ⟨cutRows A σ, hσ, isOAE_exact_cut hA σ hσ⟩

end Can464.DSmall
