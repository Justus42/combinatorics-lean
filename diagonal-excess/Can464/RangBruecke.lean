/-
Bridge from RA1/RA2 (`Can464.RangAllgemein`) to a covering array bound
(`Justus42/covering-arrays-theory`, `docs/fernziel/R3_RANG_ALLGEMEIN.md`, §1–2; the steps marked
"not formalised" in `R3_RANG_LEAN_ABNAHME_CLAUDE.md`).

Setting: `K` a finite field with `s` elements. The symbols are the points of the projective line,
`Q := ℙ K (Fin 2 → K)`, with representatives `Projectivization.rep`.

* `card_lines` (B1): `|Q| = s + 1`, from Mathlib's `Projectivization.card_of_finrank_two`.
* `exists_smul_rep_eq`, `exists_unit_smul_rep` and `isCoveringArray_rankLoss` (B2): every nonzero vector of `K²` is a
  nonzero multiple of `rep (mk v)`; with `ra1` the rank-loss set
  `A = {a : Fin (t+r) → Q | ¬ LinearIndependent K (T i (rep (a i)))}` is a covering array of
  strength `t` (definition `IsCoveringArray` below), for every choice of the maps `T`.
* `exists_coveringArray` (B3): with `ra2` there is a covering array of strength `t` with `t + r`
  columns over the `s + 1` symbols whose number of rows `N` satisfies, without division,
  `N · s^(D n) + (s+1)^n · ∏_{j<n} (s^D − s^j) ≤ (s+1)^n · s^(D n)`, `n = t + r`, `D = t + 2r − 1`.
* `isCoveringArray_univ`, `not_isCoveringArray_empty`: positive and negative control of the
  definition.
-/
module

public import Mathlib
public import Can464.RangAllgemein

@[expose] public section

namespace Can464.RangBruecke

open Module Projectivization Can464.RangAllgemein
open scoped LinearAlgebra.Projectivization

/-- Covering array of strength `t` (own, simple definition): a set `A` of rows `a : Fin n → Q`
such that for every set `F` of `t` columns the projection of `A` onto the columns `F` is onto,
i.e. every assignment `g : F → Q` of symbols to the columns in `F` occurs in some row. -/
def IsCoveringArray (t : ℕ) {n : ℕ} {Q : Type*} (A : Set (Fin n → Q)) : Prop :=
  ∀ F : Finset (Fin n), F.card = t → ∀ g : F → Q, ∃ a ∈ A, ∀ i : F, a i = g i

/-- Positive control: all words form a covering array of every strength. -/
theorem isCoveringArray_univ (t n : ℕ) (Q : Type*) [Nonempty Q] :
    IsCoveringArray t (Set.univ : Set (Fin n → Q)) := by
  classical
  intro F _ g
  refine ⟨fun i => if h : i ∈ F then g ⟨i, h⟩ else Classical.arbitrary Q, Set.mem_univ _, ?_⟩
  intro i
  simp [i.2]

/-- Negative control: the empty set is not a covering array of strength `t` once `t ≤ n` (and
there is at least one symbol). -/
theorem not_isCoveringArray_empty (t n : ℕ) (htn : t ≤ n) (Q : Type*) [Nonempty Q] :
    ¬ IsCoveringArray t (∅ : Set (Fin n → Q)) := by
  intro h
  obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := t) (by simpa using htn)
  obtain ⟨a, ha, -⟩ := h F hF (fun _ => Classical.arbitrary Q)
  exact ha

variable {K : Type*} [Field K]

/-- **B1.** The projective line over a finite field with `s` elements has `s + 1` points. -/
theorem card_lines [Fintype K] : Nat.card (ℙ K (Fin 2 → K)) = Fintype.card K + 1 := by
  rw [card_of_finrank_two K (Fin 2 → K) (Module.finrank_fin_fun K), Nat.card_eq_fintype_card]

/-- **B2, first part.** The chosen representative of the line through a nonzero vector `v` of
`K²` is a nonzero multiple of `v`: `rep (mk v) = c • v` with `c ≠ 0`. -/
theorem exists_unit_smul_rep (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (mk K v hv).rep = c • v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

/-- **B2, first part** (direction of the source): every nonzero vector `v` of `K²` is a nonzero
multiple of the chosen representative of its line, `v = c • rep (mk v)` with `c ≠ 0`. -/
theorem exists_smul_rep_eq (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • (mk K v hv).rep := by
  obtain ⟨c, hc, h⟩ := exists_unit_smul_rep v hv
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- `mk` of a representative of `p` is `p` (form usable after rewriting the vector). -/
theorem mk_eq_of_eq_rep {V : Type*} [AddCommGroup V] [Module K V]
    (p : ℙ K V) (x : V) (hx : x ≠ 0) (h : x = p.rep) : mk K x hx = p := by
  subst h
  exact mk_rep p

/-- **B2.** Let `r ≥ 1`, `D = t + 2r − 1` and `T i : K² → K^D` arbitrary linear maps. The words
over the projective line whose image vectors `T i (rep (a i))` are linearly dependent form a
covering array of strength `t` with `t + r` columns. -/
theorem isCoveringArray_rankLoss (t r : ℕ) (hr : 1 ≤ r)
    (T : Fin (t + r) → (Fin 2 → K) →ₗ[K] (Fin (t + 2 * r - 1) → K)) :
    IsCoveringArray t
      {a : Fin (t + r) → ℙ K (Fin 2 → K) |
        ¬ LinearIndependent K (fun i => T i ((a i).rep))} := by
  classical
  intro F hF g
  -- the fixed representatives on `F`
  let u : Fin (t + r) → Fin 2 → K := fun i => if h : i ∈ F then (g ⟨i, h⟩).rep else 0
  have hu : ∀ i ∈ F, u i ≠ 0 := by
    intro i hi
    simp only [u, hi, ↓reduceDIte]
    exact rep_nonzero _
  obtain ⟨u', hu'0, hu'F, hdep⟩ := ra1 t r hr T F hF u hu
  let a : Fin (t + r) → ℙ K (Fin 2 → K) := fun i => mk K (u' i) (hu'0 i)
  refine ⟨a, ?_, ?_⟩
  · -- `rep (a i)` is a nonzero multiple of `u' i`, so dependence carries over
    choose c hc hrep using fun i => exists_unit_smul_rep (u' i) (hu'0 i)
    show ¬ LinearIndependent K (fun i => T i ((a i).rep))
    rwa [linearIndependent_rep_iff T u' (fun i => (a i).rep) c hc hrep]
  · intro i
    refine mk_eq_of_eq_rep _ _ _ ?_
    rw [hu'F i i.2]
    simp [u, i.2]

/-- **B3.** For a finite field with `s` elements, `r ≥ 1`, `n = t + r`, `D = t + 2r − 1`: there is
a covering array of strength `t` with `n` columns over the `s + 1` points of the projective line
whose number of rows `N` satisfies
`N · s^(D n) + (s+1)^n · ∏_{j<n} (s^D − s^j) ≤ (s+1)^n · s^(D n)`,
i.e. `N ≤ (s+1)^n · (1 − ∏_{h=r}^{t+2r−1} (1 − s^(−h)))`. -/
theorem exists_coveringArray [Fintype K] (t r : ℕ) (hr : 1 ≤ r) :
    ∃ A : Finset (Fin (t + r) → ℙ K (Fin 2 → K)),
      IsCoveringArray t (A : Set (Fin (t + r) → ℙ K (Fin 2 → K))) ∧
      A.card * Fintype.card K ^ ((t + 2 * r - 1) * (t + r))
          + (Fintype.card K + 1) ^ (t + r) *
              ∏ j : Fin (t + r), (Fintype.card K ^ (t + 2 * r - 1) - Fintype.card K ^ (j : ℕ))
        ≤ (Fintype.card K + 1) ^ (t + r) * Fintype.card K ^ ((t + 2 * r - 1) * (t + r)) := by
  classical
  let _ : Fintype (ℙ K (Fin 2 → K)) := Fintype.ofFinite _
  have hQ : Fintype.card (ℙ K (Fin 2 → K)) = Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, card_lines]
  obtain ⟨T, hT⟩ := ra2 t r hr (fun p : ℙ K (Fin 2 → K) => p.rep) rep_nonzero
  refine ⟨Finset.univ.filter fun a : Fin (t + r) → ℙ K (Fin 2 → K) =>
      ¬ LinearIndependent K (fun i => T i ((a i).rep)), ?_, ?_⟩
  · have h := isCoveringArray_rankLoss t r hr T
    simpa [Finset.coe_filter] using h
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hQ] at hT
    exact hT

end Can464.RangBruecke
