/-
Proof of `K4Corollary` of `K4RestChallenge.lean`, commissioned by `Justus42/covering-arrays-theory`,
`docs/fernziel/AUFTRAG_LEAN_K4_REST.md`. Source: `R1_ELEGANZ_CHATGPT.md` §4.1.

Route (fibres): write `t = m + 3`. Embed `Fin (m + (q + 2))` into the `k ≥ q + t − 1` columns
(`Fin.castLE`); the first `m` columns are fixed, the last `q + 2` carry the fibres. For every word
`z` on the fixed columns the rows with that word form a `CA(N_z; 3, q + 2, q)` (`fiber_isCA`): a
triple prescribed together with `z` is a prescribed `t`-tuple. Every row index lies in exactly one
fibre, so `N = Σ_z N_z` over `q^m` words (`card_eq_sum_fibers`). K4-fin from 81 gives
`q³ < 9 Δ_z²` with `Δ_z = N_z − q³ ≥ 0`; with `δ = min_z Δ_z`: `N − q^t = Σ_z Δ_z ≥ q^m δ ≥ 0`, so
`9 (N − q^t)² ≥ q^{2m} · 9 δ² > q^{2m} q³ = q^{2t−3}`.
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K3FinChain
public import Can464.K4RestChallenge
public import Can464.K4RestChain

@[expose] public section

namespace Can464.K4Rest

open Finset

section Fibres

variable {N m p k q : ℕ}

/-- The `j`-th fixed column. -/
def fixCol (h : m + p ≤ k) (j : Fin m) : Fin k := Fin.castLE h (Fin.castAdd p j)

/-- The `c`-th fibre column. -/
def fibCol (h : m + p ≤ k) (c : Fin p) : Fin k := Fin.castLE h (Fin.natAdd m c)

/-- The rows whose word on the fixed columns is `z`. -/
def fiberRows (h : m + p ≤ k) (A : Fin N → Fin k → Fin q) (z : Fin m → Fin q) : Finset (Fin N) :=
  univ.filter fun r => (fun j => A r (fixCol h j)) = z

/-- The fibre of `z` as an array on the `p` fibre columns (rows enumerated by `equivFin`). -/
noncomputable def fiberArray (h : m + p ≤ k) (A : Fin N → Fin k → Fin q) (z : Fin m → Fin q) :
    Fin (fiberRows h A z).card → Fin p → Fin q :=
  fun i c => A ((fiberRows h A z).equivFin.symm i).1 (fibCol h c)

theorem fixCol_val (h : m + p ≤ k) (j : Fin m) : (fixCol h j).val = j.val := rfl

theorem fibCol_val (h : m + p ≤ k) (c : Fin p) : (fibCol h c).val = m + c.val := rfl

theorem fixCol_injective (h : m + p ≤ k) : Function.Injective (fixCol h) := by
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  simpa [fixCol_val] using this

theorem fibCol_injective (h : m + p ≤ k) : Function.Injective (fibCol h) := by
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  simp only [fibCol_val] at this
  omega

/-- Every fibre is a covering array of strength 3 on the `p` fibre columns. -/
theorem fiber_isCA (hq : 0 < q) (h : m + p ≤ k) {A : Fin N → Fin k → Fin q}
    (hA : IsCoveringArray N (m + 3) k q A) (z : Fin m → Fin q) :
    IsCoveringArray (fiberRows h A z).card 3 p q (fiberArray h A z) := by
  classical
  intro T hT u
  -- the `t = m + 3` columns: the fixed ones and the images of `T`
  set F : Finset (Fin k) := univ.map ⟨fixCol h, fixCol_injective h⟩ with hF
  set G : Finset (Fin k) := T.map ⟨fibCol h, fibCol_injective h⟩ with hG
  have hdisj : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro c hcF hcG
    rw [hF, Finset.mem_map] at hcF
    rw [hG, Finset.mem_map] at hcG
    obtain ⟨j, -, rfl⟩ := hcF
    obtain ⟨x, -, hx⟩ := hcG
    have := congrArg Fin.val hx
    simp only [Function.Embedding.coeFn_mk, fixCol_val, fibCol_val] at this
    have := j.isLt
    omega
  have hcard : (F ∪ G).card = m + 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hF, hG, Finset.card_map, Finset.card_map, card_univ,
      Fintype.card_fin, hT]
  -- the prescribed values on all `k` columns
  let w : Fin k → Fin q := fun c =>
    if h1 : c.val < m then z ⟨c.val, h1⟩
    else if h2 : c.val - m < p then
      (if hx : (⟨c.val - m, h2⟩ : Fin p) ∈ T then u ⟨⟨c.val - m, h2⟩, hx⟩ else ⟨0, hq⟩)
    else ⟨0, hq⟩
  obtain ⟨i, hi⟩ := hA (F ∪ G) hcard fun c => w c.1
  have hfix : ∀ j : Fin m, A i (fixCol h j) = z j := by
    intro j
    have hmem : fixCol h j ∈ F ∪ G :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, mem_univ _, rfl⟩)
    have := hi ⟨fixCol h j, hmem⟩
    simp only at this
    rw [this]
    simp only [w]
    split_ifs with g1
    · rfl
    all_goals exact absurd j.isLt g1
  have hfib : ∀ (c : Fin p) (hc : c ∈ T), A i (fibCol h c) = u ⟨c, hc⟩ := by
    intro c hc
    have hmem : fibCol h c ∈ F ∪ G :=
      Finset.mem_union_right _ (Finset.mem_map.mpr ⟨c, hc, rfl⟩)
    have := hi ⟨fibCol h c, hmem⟩
    simp only at this
    rw [this]
    have h1 : ¬ (fibCol h c).val < m := by rw [fibCol_val]; omega
    have h2 : (fibCol h c).val - m < p := by rw [fibCol_val]; omega
    simp only [w]
    split_ifs with g1
    · congr 1
      apply Subtype.ext
      apply Fin.ext
      simp [fibCol_val]
    · exfalso
      apply g1
      convert hc using 1
      apply Fin.ext
      simp [fibCol_val]
  have hmemR : i ∈ fiberRows h A z := by
    unfold fiberRows
    rw [Finset.mem_filter]
    exact ⟨mem_univ _, funext hfix⟩
  refine ⟨(fiberRows h A z).equivFin ⟨i, hmemR⟩, fun c => ?_⟩
  unfold fiberArray
  simp only [Equiv.symm_apply_apply]
  exact hfib c.1 c.2

/-- Every row index lies in exactly one fibre: `N = Σ_z N_z`. -/
theorem card_eq_sum_fibers (h : m + p ≤ k) (A : Fin N → Fin k → Fin q) :
    N = ∑ z : Fin m → Fin q, (fiberRows h A z).card := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N)))
    (t := (univ : Finset (Fin m → Fin q))) (f := fun r => fun j => A r (fixCol h j))
    (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  exact this

end Fibres

/-- The root-free sum step: `Δ_z ≥ 0` and `c < 9 Δ_z²` for every one of `M ≥ 1` fibres give
`M² c < 9 (Σ_z Δ_z)²`. -/
theorem sum_step {ι : Type*} [Fintype ι] [Nonempty ι] (Δ : ι → ℚ) (c : ℚ) (hΔ : ∀ z, 0 ≤ Δ z)
    (hc : ∀ z, c < 9 * Δ z ^ 2) :
    (Fintype.card ι : ℚ) ^ 2 * c < 9 * (∑ z, Δ z) ^ 2 := by
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_min_image (univ : Finset ι) Δ univ_nonempty
  set M : ℚ := (Fintype.card ι : ℚ)
  have hM : (0 : ℚ) < M := by
    simp only [M]
    exact_mod_cast Fintype.card_pos
  have hsum : M * Δ z₀ ≤ ∑ z, Δ z := by
    have := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset ι)) => hz₀ z (mem_univ z)
    simpa [M, sum_const, card_univ, nsmul_eq_mul] using this
  have hδ0 := hΔ z₀
  have h1 : (M * Δ z₀) ^ 2 ≤ (∑ z, Δ z) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
  have h2 : M ^ 2 * c < M ^ 2 * (9 * Δ z₀ ^ 2) := mul_lt_mul_of_pos_left (hc z₀) (by positivity)
  have e : M ^ 2 * (9 * Δ z₀ ^ 2) = 9 * (M * Δ z₀) ^ 2 := by ring
  linarith

/-- **Corollary** (statement `K4Corollary`). -/
theorem k4Corollary : K4Corollary := by
  intro t q k N ht hq hodd hk A hA
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  have hk' : m + (q + 2) ≤ k := by omega
  have hq0 : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
  -- fibres
  set Δ : (Fin m → Fin q) → ℚ :=
    fun z => ((fiberRows hk' A z).card : ℚ) - (q : ℚ) ^ 3 with hΔd
  have hfib : ∀ z, IsCoveringArray (fiberRows hk' A z).card 3 (q + 2) q (fiberArray hk' A z) :=
    fun z => fiber_isCA hq0 hk' hA z
  have hΔ0 : ∀ z, 0 ≤ Δ z := fun z =>
    K3Fin.excessD_nonneg (show 1 ≤ q by omega) (hfib z)
  have hΔc : ∀ z, (q : ℚ) ^ 3 < 9 * Δ z ^ 2 := fun z =>
    k4FinBound81 q _ hq hodd _ (hfib z)
  have hstep := sum_step Δ ((q : ℚ) ^ 3) hΔ0 hΔc
  -- `N − q^t = Σ_z Δ_z`
  have hcardM : (Fintype.card (Fin m → Fin q) : ℚ) = (q : ℚ) ^ m := by
    simp [Fintype.card_fin]
  have hN : (N : ℚ) - (q : ℚ) ^ (m + 3) = ∑ z, Δ z := by
    have hNs := card_eq_sum_fibers hk' A
    have : (N : ℚ) = ∑ z : Fin m → Fin q, ((fiberRows hk' A z).card : ℚ) := by
      exact_mod_cast hNs
    rw [this]
    simp only [hΔd, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hcardM]
    ring
  rw [hN]
  rw [hcardM] at hstep
  have e : (q : ℚ) ^ (2 * (m + 3) - 3) = ((q : ℚ) ^ m) ^ 2 * (q : ℚ) ^ 3 := by
    rw [show 2 * (m + 3) - 3 = 2 * m + 3 by omega]
    ring
  rw [e]
  exact hstep

end Can464.K4Rest
