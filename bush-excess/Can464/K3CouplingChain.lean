/-
Proofs of `RowTripleIdentity` and `CouplingBound` of `K3CouplingChallenge.lean` (Glieder 1, 2, 5, 6
of `docs/fernziel/K3_LEAN_MACHBARKEIT.md`; source `R1_KOPPLUNG_SUPERLINEAR.md` §2, §3.1, §3.5, §4),
commissioned by `Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_A.md`.

Route:
* Glied 2, (2.4): `Σ_{|J| = 3} n_J(r|_J) = Σ_s C(a(r, s), 3)` by double counting (pairs `J`, `s`
  with `J ⊆ agree(r, s)`); the term `s = r` is `C(k, 3)`, the number of sets `J`
  (`rowTripleIdentity`).
* Glied 1: from strength 3, `n_{c₁c₂}(a, b) ≥ q` and `n_c(a) ≥ q²` (`q_le_pairCount`,
  `sq_le_colCount`); marginal `Σ_a n_{c₁c₂}(a, b) = n_{c₂}(b)` (`sum_pairCount`).
* Glied 5, §3.1 and §3.5, with the fixed column `j = 0`: the other columns are `i.succ`,
  `i : Fin (q + 1)`. Points `Option (Fin (q + 1) × Fin q)` (`none` is `∞`), blocks indexed by
  `{s // A s 0 = σ} ⊕ Fin (q + 1)`: the row blocks `L_s` and the axis blocks `G_i`. Transversal
  `X = {∞} ∪ {(i, r_{i.succ})}`. Then `D = Σ_i (n_{0, i.succ}(σ, r_{i.succ}) − q)` (`cut_excess`)
  and `T = Σ_{s : s_0 = σ} C(a(r, s), 3)` (`cut_triples`), and the parity lemma applies
  (`cut_bound`).
* Glied 6, §4: sum over `σ ≠ r_0`; `Σ_σ T ≤ H(r)` by (2.4), `Σ_σ D ≤ S(r)` by the marginal and
  nonnegativity (`couplingBound`).
-/
module

public import Mathlib
public import Can464.K3CouplingChallenge
public import Can464.K3CouplingParity

@[expose] public section

namespace Can464.K3Coupling

open Finset

/-! ### Glied 2: `H(r) = Σ_{s ≠ r} C(a(r, s), 3)` -/

section Glied2

variable {N k q : ℕ}

theorem filter_powersetCard_eq (A : Fin N → Fin k → Fin q) (r s : Fin N) :
    ((univ : Finset (Fin k)).powersetCard 3).filter (fun J => ∀ i ∈ J, A s i = A r i)
      = (univ.filter fun i => A r i = A s i).powersetCard 3 := by
  ext J
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨fun i hi => ?_, hc⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (h i hi).symm
  · rintro ⟨hsub, hc⟩
    refine ⟨hc, fun i hi => ?_⟩
    have := hsub hi
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.symm

theorem sum_agreeCount (A : Fin N → Fin k → Fin q) (r : Fin N) :
    ∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, agreeCount A J r
      = ∑ s, (agreements A r s).choose 3 := by
  unfold agreeCount agreements
  rw [sum_card_filter_comm ((univ : Finset (Fin k)).powersetCard 3) univ
    (fun J s => ∀ i ∈ J, A s i = A r i)]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_powersetCard_eq, card_powersetCard]

/-- **(2.4)** (statement `RowTripleIdentity`). -/
theorem rowTripleIdentity : RowTripleIdentity := by
  intro N k q A r
  have h := sum_agreeCount A r
  have hrr : agreements A r r = k := by simp [agreements]
  rw [← add_sum_erase _ _ (mem_univ r), hrr] at h
  have h' : ((∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, agreeCount A J r : ℕ) : ℤ)
      = ((k.choose 3 + ∑ s ∈ univ.erase r, (agreements A r s).choose 3 : ℕ) : ℤ) := by
    rw [h]
  push_cast at h'
  unfold rowH tripleExcess
  rw [sum_sub_distrib, h', sum_const, card_powersetCard, card_univ, Fintype.card_fin]
  simp

end Glied2

/-! ### Glied 1: counts from strength 3 -/

section Glied1

variable {N k q : ℕ}

/-- `n_{c₁c₂}(a, b)`: the number of row indices with `a` in column `c₁` and `b` in column `c₂`. -/
def pairCount (A : Fin N → Fin k → Fin q) (c₁ c₂ : Fin k) (a b : Fin q) : ℕ :=
  (univ.filter fun s => A s c₁ = a ∧ A s c₂ = b).card

theorem exists_row3 {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    {c₁ c₂ c₃ : Fin k} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (x₁ x₂ x₃ : Fin q) :
    ∃ s, A s c₁ = x₁ ∧ A s c₂ = x₂ ∧ A s c₃ = x₃ := by
  have hT : ({c₁, c₂, c₃} : Finset (Fin k)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  obtain ⟨s, hs⟩ := hA {c₁, c₂, c₃} hT
    (fun c => if c.1 = c₁ then x₁ else if c.1 = c₂ then x₂ else x₃)
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa using hs ⟨c₁, by simp⟩
  · simpa [Ne.symm h12] using hs ⟨c₂, by simp⟩
  · simpa [Ne.symm h13, Ne.symm h23] using hs ⟨c₃, by simp⟩

theorem exists_third (hk : 3 ≤ k) (c₁ c₂ : Fin k) : ∃ c, c ≠ c₁ ∧ c ≠ c₂ := by
  have h1 := pred_card_le_card_erase (s := univ.erase c₁) (a := c₂)
  have h2 := pred_card_le_card_erase (s := (univ : Finset (Fin k))) (a := c₁)
  rw [card_univ, Fintype.card_fin] at h2
  obtain ⟨c, hc⟩ : ((univ.erase c₁).erase c₂).Nonempty := card_pos.mp (by omega)
  simp only [mem_erase, mem_univ, and_true] at hc
  exact ⟨c, hc.2, hc.1⟩

/-- `n_{c₁c₂}(a, b) ≥ q`, i.e. `δ_{c₁c₂}(a, b) ≥ 0` (§2, nonnegativity). -/
theorem q_le_pairCount {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {c₁ c₂ : Fin k} (h12 : c₁ ≠ c₂) (a b : Fin q) : q ≤ pairCount A c₁ c₂ a b := by
  obtain ⟨c₃, h31, h32⟩ := exists_third hk c₁ c₂
  choose f hf using fun x : Fin q => exists_row3 hA h12 (Ne.symm h31) (Ne.symm h32) a b x
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx := (hf x).2.2
    rw [hxy, (hf y).2.2] at hx
    exact hx.symm
  calc q = (univ.image f).card := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ pairCount A c₁ c₂ a b := by
        refine card_le_card fun s hs => ?_
        obtain ⟨x, -, rfl⟩ := mem_image.mp hs
        simp [(hf x).1, (hf x).2.1]

/-- `n_c(a) ≥ q²`, i.e. `e_c(a) ≥ 0` (§2, nonnegativity). -/
theorem sq_le_colCount {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) (c₁ : Fin k) (a : Fin q) : q ^ 2 ≤ colCount A c₁ a := by
  obtain ⟨c₂, h21, -⟩ := exists_third hk c₁ c₁
  obtain ⟨c₃, h31, h32⟩ := exists_third hk c₁ c₂
  choose f hf using fun x : Fin q × Fin q =>
    exists_row3 hA (Ne.symm h21) (Ne.symm h31) (Ne.symm h32) a x.1 x.2
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := (hf x).2.1
    have h2 := (hf x).2.2
    rw [hxy, (hf y).2.1] at h1
    rw [hxy, (hf y).2.2] at h2
    exact Prod.ext h1.symm h2.symm
  calc q ^ 2 = (univ.image f).card := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    _ ≤ colCount A c₁ a := by
        refine card_le_card fun s hs => ?_
        obtain ⟨x, -, rfl⟩ := mem_image.mp hs
        simp [(hf x).1]

/-- Marginal (2.2), first part: `Σ_a n_{c₁c₂}(a, b) = n_{c₂}(b)`. -/
theorem sum_pairCount (A : Fin N → Fin k → Fin q) (c₁ c₂ : Fin k) (b : Fin q) :
    ∑ a, pairCount A c₁ c₂ a b = colCount A c₂ b := by
  unfold pairCount colCount
  rw [card_eq_sum_card_fiberwise (f := fun s => A s c₁) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_filter]
  congr 1
  ext s
  simp [and_comm]

end Glied1

/-! ### Glied 5: one symbol cut as a pair covering -/

section Glied5

variable {N q : ℕ}

/-- Points `{∞} ∪ (I × V)` with `I = {1, …, q + 1}` (column `i.succ`) and `∞ = none`. -/
abbrev Pt (q : ℕ) := Option (Fin (q + 1) × Fin q)

/-- Block indices: the cut rows `{s // A s 0 = σ}` and the axes `Fin (q + 1)`. -/
abbrev Idx (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) := {s : Fin N // A s 0 = σ} ⊕ Fin (q + 1)

/-- The trace `i ↦ (i, A s i.succ)` of a row on the columns `≠ 0`. -/
def lineEmb (A : Fin N → Fin (q + 2) → Fin q) (s : Fin N) : Fin (q + 1) ↪ Pt q :=
  ⟨fun i => some (i, A s i.succ), by
    intro i j h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1⟩

/-- The axis `a ↦ (i, a)`. -/
def axisEmb (i : Fin (q + 1)) : Fin q ↪ Pt q :=
  ⟨fun a => some (i, a), by
    intro a b h
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact h⟩

/-- Row block `L_s = {(i, s_i) : i ≠ 0}`. -/
def rowBlock (A : Fin N → Fin (q + 2) → Fin q) (s : Fin N) : Finset (Pt q) :=
  univ.map (lineEmb A s)

/-- Axis block `G_i = {∞} ∪ ({i} × V)`. -/
def axisBlock (i : Fin (q + 1)) : Finset (Pt q) :=
  cons none (univ.map (axisEmb i)) (by simp [axisEmb])

/-- The indexed block family of the cut `0 = σ`. -/
def cutBlocks (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) : Idx A σ → Finset (Pt q)
  | Sum.inl s => rowBlock A s.1
  | Sum.inr i => axisBlock i

/-- Transversal `X = {∞} ∪ {(i, r_i) : i ≠ 0}` of the row `r`. -/
def transversal (A : Fin N → Fin (q + 2) → Fin q) (r : Fin N) : Finset (Pt q) :=
  cons none (univ.map (lineEmb A r)) (by simp [lineEmb])

theorem some_mem_rowBlock (A : Fin N → Fin (q + 2) → Fin q) (s : Fin N) (i : Fin (q + 1))
    (a : Fin q) : some (i, a) ∈ rowBlock A s ↔ A s i.succ = a := by
  simp [rowBlock, lineEmb]

theorem none_notMem_rowBlock (A : Fin N → Fin (q + 2) → Fin q) (s : Fin N) :
    (none : Pt q) ∉ rowBlock A s := by
  simp [rowBlock, lineEmb]

theorem some_mem_axisBlock (i i' : Fin (q + 1)) (a : Fin q) :
    some (i', a) ∈ axisBlock i ↔ i' = i := by
  simp [axisBlock, axisEmb, eq_comm]

theorem none_mem_axisBlock (i : Fin (q + 1)) : (none : Pt q) ∈ axisBlock i := by
  simp [axisBlock]

theorem some_mem_transversal (A : Fin N → Fin (q + 2) → Fin q) (r : Fin N) (i : Fin (q + 1))
    (a : Fin q) : some (i, a) ∈ transversal A r ↔ A r i.succ = a := by
  simp [transversal, lineEmb]

theorem none_mem_transversal (A : Fin N → Fin (q + 2) → Fin q) (r : Fin N) :
    (none : Pt q) ∈ transversal A r := by
  simp [transversal]

theorem card_Pt (q : ℕ) : Fintype.card (Pt q) = q ^ 2 + q + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_cutBlocks (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) (b : Idx A σ) :
    (cutBlocks A σ b).card = q + 1 := by
  rcases b with s | i
  · simp [cutBlocks, rowBlock]
  · simp only [cutBlocks, axisBlock]
    rw [card_cons, card_map, card_univ, Fintype.card_fin]

theorem card_transversal (A : Fin N → Fin (q + 2) → Fin q) (r : Fin N) :
    (transversal A r).card = q + 2 := by
  rw [transversal, card_cons, card_map, card_univ, Fintype.card_fin]

/-- Every pair of distinct points lies in a block (§3.1): pairs with `∞` or on one axis in an
axis block, all other pairs in a row block by strength 3 on the columns `0, i.succ, i'.succ`. -/
theorem cut_cover {A : Fin N → Fin (q + 2) → Fin q} (hA : IsCoveringArray N 3 (q + 2) q A)
    (σ : Fin q) (p p' : Pt q) (h : p ≠ p') :
    ∃ b, p ∈ cutBlocks A σ b ∧ p' ∈ cutBlocks A σ b := by
  rcases p with _ | ⟨i, a⟩ <;> rcases p' with _ | ⟨i', a'⟩
  · exact absurd rfl h
  · exact ⟨Sum.inr i', none_mem_axisBlock i', (some_mem_axisBlock i' i' a').mpr rfl⟩
  · exact ⟨Sum.inr i, (some_mem_axisBlock i i a).mpr rfl, none_mem_axisBlock i⟩
  · by_cases hii : i = i'
    · subst hii
      exact ⟨Sum.inr i, (some_mem_axisBlock i i a).mpr rfl, (some_mem_axisBlock i i a').mpr rfl⟩
    · have h01 : (0 : Fin (q + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h02 : (0 : Fin (q + 2)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      have h12 : i.succ ≠ i'.succ := fun e => hii (Fin.succ_injective _ e)
      obtain ⟨s, hs0, hs1, hs2⟩ := exists_row3 hA h01 h02 h12 σ a a'
      exact ⟨Sum.inl ⟨s, hs0⟩, (some_mem_rowBlock A s i a).mpr hs1,
        (some_mem_rowBlock A s i' a').mpr hs2⟩

/-- `ρ` of a point, split over the two kinds of blocks. -/
theorem blockDegree_cut (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) (x : Pt q) :
    blockDegree (cutBlocks A σ) x
      = ∑ s ∈ univ.filter (fun s => A s 0 = σ), (if x ∈ rowBlock A s then 1 else 0)
        + ∑ i, (if x ∈ axisBlock i then 1 else 0) := by
  unfold blockDegree
  rw [card_filter, Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_subtype (p := fun s => A s 0 = σ) (univ.filter fun s => A s 0 = σ)
    (fun s => by simp) (fun s => if x ∈ rowBlock A s then 1 else 0)]
  rfl

theorem blockDegree_none (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) :
    blockDegree (cutBlocks A σ) none = q + 1 := by
  rw [blockDegree_cut]
  simp [none_notMem_rowBlock, none_mem_axisBlock]

theorem blockDegree_some (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) (i : Fin (q + 1))
    (a : Fin q) :
    blockDegree (cutBlocks A σ) (some (i, a)) = pairCount A 0 i.succ σ a + 1 := by
  rw [blockDegree_cut]
  simp only [some_mem_rowBlock, some_mem_axisBlock]
  congr 1
  · rw [← card_filter, filter_filter]
    rfl
  · simp

/-- `D` of the cut `0 = σ` (§3.2): `D = Σ_{i ≠ 0} δ_{0i}(σ, r_i)`, the point `∞` contributing `0`. -/
theorem cut_excess (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) (r : Fin N) :
    transversalExcess q (cutBlocks A σ) (transversal A r)
      = ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q) := by
  unfold transversalExcess transversal
  rw [sum_cons, sum_map, blockDegree_none]
  push_cast
  rw [sub_self, zero_add]
  refine sum_congr rfl fun i _ => ?_
  change (blockDegree (cutBlocks A σ) (some (i, A r i.succ)) : ℤ) - _ = _
  rw [blockDegree_some]
  push_cast
  ring

/-- `|L_s ∩ X| = a(r, s)` for a cut row `s` (`s_0 = σ ≠ r_0`), §3.5. -/
theorem card_rowBlock_inter (A : Fin N → Fin (q + 2) → Fin q) (r s : Fin N)
    (hs : A s 0 ≠ A r 0) : (rowBlock A s ∩ transversal A r).card = agreements A r s := by
  rw [← Finset.filter_mem_eq_inter, card_filter, rowBlock, sum_map, agreements, card_filter]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [lineEmb, Function.Embedding.coeFn_mk, some_mem_transversal, Ne.symm hs,
    ↓reduceIte, zero_add]

/-- `|G_i ∩ X| = 2`: the axis blocks contribute nothing to `T` (§3.5). -/
theorem card_axisBlock_inter (A : Fin N → Fin (q + 2) → Fin q) (r : Fin N) (i : Fin (q + 1)) :
    (axisBlock i ∩ transversal A r).card = 2 := by
  rw [← Finset.filter_mem_eq_inter, card_filter, axisBlock, sum_cons, sum_map]
  simp only [none_mem_transversal, ↓reduceIte]
  simp only [axisEmb, Function.Embedding.coeFn_mk, some_mem_transversal]
  simp

/-- `T` of the cut `0 = σ ≠ r_0`: (3.5), `T = Σ_{s : s_0 = σ} C(a(r, s), 3)`. -/
theorem cut_triples (A : Fin N → Fin (q + 2) → Fin q) (σ : Fin q) (r : Fin N)
    (hσ : σ ≠ A r 0) :
    transversalTriples (cutBlocks A σ) (transversal A r)
      = ∑ s ∈ univ.filter (fun s => A s 0 = σ), (agreements A r s).choose 3 := by
  unfold transversalTriples
  rw [Fintype.sum_sum_type]
  have h23 : (2 : ℕ).choose 3 = 0 := by decide
  simp only [cutBlocks, card_axisBlock_inter, h23, sum_const_zero, add_zero]
  rw [Finset.sum_subtype (p := fun s => A s 0 = σ) (univ.filter fun s => A s 0 = σ)
    (fun s => by simp) (fun s : Fin N => ((agreements A r s).choose 3 : ℕ))]
  refine sum_congr rfl fun s _ => ?_
  rw [card_rowBlock_inter A r s.1 (by rw [s.2]; exact hσ)]

/-- **Glied 5**: the parity lemma for the cut `0 = σ`, `σ ≠ r_0`. -/
theorem cut_bound {A : Fin N → Fin (q + 2) → Fin q} (hA : IsCoveringArray N 3 (q + 2) q A)
    (hodd : Odd q) (r : Fin N) (σ : Fin q) (hσ : σ ≠ A r 0) :
    (q : ℤ) ^ 2 - 1
      ≤ 4 * (q : ℤ) * ((∑ s ∈ univ.filter (fun s => A s 0 = σ), (agreements A r s).choose 3 : ℕ) : ℤ)
        + 2 * (q : ℤ) * ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q) := by
  have h := parityLemma (Pt q) (Idx A σ) q (cutBlocks A σ) (transversal A r) hodd (card_Pt q)
    (card_cutBlocks A σ) (cut_cover hA σ) (card_transversal A r)
  rwa [cut_triples A σ r hσ, cut_excess] at h

end Glied5

/-! ### Glied 6: coupling of all cuts of column `0` -/

/-- **Coupling inequality (4.1)** (statement `CouplingBound`). -/
theorem couplingBound : CouplingBound := by
  intro q N hq hodd A hA r
  have hk : 3 ≤ q + 2 := by omega
  have hq0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  -- (P) for every cut `σ ≠ r_0`, summed
  have hsum := sum_le_sum fun σ (hσ : σ ∈ univ.erase (A r 0)) =>
    cut_bound hA hodd r σ (mem_erase.mp hσ).1
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  push_cast [show 1 ≤ q by omega] at hsum
  -- `Σ_σ T ≤ H(r)`
  have hT : ∑ σ ∈ univ.erase (A r 0),
      ((∑ s ∈ univ.filter (fun s => A s 0 = σ), (agreements A r s).choose 3 : ℕ) : ℤ)
        ≤ rowH A r := by
    rw [rowTripleIdentity N (q + 2) q A r]
    have hfib : ∑ σ ∈ univ.erase (A r 0),
        ((∑ s ∈ univ.filter (fun s => A s 0 = σ), (agreements A r s).choose 3 : ℕ) : ℤ)
          = ∑ s ∈ univ.filter (fun s => A s 0 ≠ A r 0), (((agreements A r s).choose 3 : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun s => A s 0 ≠ A r 0)
        (t := univ.erase (A r 0)) (g := fun s => A s 0)
        (by intro s hs; simpa using hs)]
      refine sum_congr rfl fun σ hσ => ?_
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact ⟨by rw [h]; exact (mem_erase.mp hσ).1, h⟩
      · exact fun h => h.2
    rw [hfib]
    refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => by positivity)
    simp only [mem_filter, mem_univ, true_and] at hs
    exact mem_erase.mpr ⟨fun h => hs (h ▸ rfl), mem_univ _⟩
  -- `Σ_σ D ≤ S(r)`
  have hD : ∑ σ ∈ univ.erase (A r 0),
      ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q) ≤ rowS A r := by
    have hnn : ∀ σ, 0 ≤ ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q) := by
      intro σ
      refine sum_nonneg fun i _ => ?_
      have := q_le_pairCount hA hk (Fin.succ_ne_zero i).symm σ (A r i.succ)
      omega
    have hall : ∑ σ, ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q)
        = ∑ i : Fin (q + 1), colExcess A i.succ (A r i.succ) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := sum_pairCount A 0 i.succ (A r i.succ)
      have h' : ∑ σ, (pairCount A 0 i.succ σ (A r i.succ) : ℤ)
          = (colCount A i.succ (A r i.succ) : ℤ) := by exact_mod_cast this
      rw [h', colExcess]
      ring
    have h0 : 0 ≤ colExcess A 0 (A r 0) := by
      have := sq_le_colCount hA hk 0 (A r 0)
      unfold colExcess
      have : ((q ^ 2 : ℕ) : ℤ) ≤ (colCount A 0 (A r 0) : ℤ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hS : rowS A r = colExcess A 0 (A r 0) + ∑ i : Fin (q + 1), colExcess A i.succ (A r i.succ) := by
      rw [rowS, Fin.sum_univ_succ]
    have hsplit := Finset.add_sum_erase (univ : Finset (Fin q))
      (fun σ => ∑ i : Fin (q + 1), ((pairCount A 0 i.succ σ (A r i.succ) : ℤ) - q)) (mem_univ (A r 0))
    have := hnn (A r 0)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℤ) ≤ 4 * q)
  have h2 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℤ) ≤ 2 * q)
  push_cast at h1 hsum ⊢
  linarith

end Can464.K3Coupling
