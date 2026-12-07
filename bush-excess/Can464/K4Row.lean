/-
Proof of `RowLargeBound` ((M7) of `R1_EXPONENT_32_CHATGPT.md` §5.1) of `K4Challenge.lean`,
commissioned by `Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K4.md`. Builds on
stage A (`K3CouplingChain.lean`, strength-3 counts) and stage B (`K3FinChain.lean`, (2.3) per row).

Route (§5.1), for a row `r` and `b ≥ 0`, with `x_i = e_i(r_i) ≥ 0`:
* `δ_ij(r) ≤ e_i(r_i)` (`pair_le_col`): `n_i(r_i) = Σ_c n_ij(r_i, c) ≥ n_ij(r) + (q − 1) q`;
  with (2.3) `m_J(r) ≤ e_i(r_i)` for `i ∈ J` (`triple_le_col`).
* A summand `(m_J − b)_+ > 0` lies on a triangle of the graph `E = {e : δ_e(r) > b}` and is at most
  `m_J ≤ (1/3) Σ_{i ∈ J} x_i`.
* `Σ_{J triangle} Σ_{i ∈ J} x_i = Σ_i x_i t_i`, `t_i = #(triangles through i) ≤ |E| = h_b(r)` (the
  triangle `J ∋ i` is determined by its opposite edge `J ∖ {i}`).
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K3FinChain
public import Can464.K3CouplingChain

@[expose] public section

namespace Can464.K3Fin

open Finset

section M7

variable {N q : ℕ}

/-- `n_ij(r) + q² ≤ n_i(r_i) + q`: the other `q − 1` symbols in column `j` each occur with
`(r_i, ·)` on at least `q` rows. -/
theorem pair_add_le_col {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {i j : Fin k} (hij : i ≠ j) (r : Fin N) :
    agreeCount A {i, j} r + q * q ≤ colCount A i (A r i) + q := by
  have hfib := card_eq_sum_card_fiberwise (f := fun s => A s j)
    (s := univ.filter fun s => A s i = A r i) (t := (univ : Finset (Fin q)))
    (fun _ _ => mem_univ _)
  unfold colCount agreeCount
  rw [hfib, ← add_sum_erase _ _ (mem_univ (A r j))]
  have hfirst : ((univ.filter fun s => A s i = A r i).filter fun s => A s j = A r j)
      = univ.filter fun s => ∀ c ∈ ({i, j} : Finset (Fin k)), A s c = A r c := by
    rw [filter_filter]
    congr 1
    ext s
    simp
  rw [hfirst]
  have hrest : ∀ c ∈ (univ : Finset (Fin q)).erase (A r j),
      q ≤ ((univ.filter fun s => A s i = A r i).filter fun s => A s j = c).card := by
    intro c _
    have h := K3Coupling.q_le_pairCount hA hk hij (A r i) c
    unfold K3Coupling.pairCount at h
    rw [filter_filter]
    exact h
  have hsum := sum_le_sum hrest
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    at hsum
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by
    have : 1 ≤ q := Fin.pos_iff_nonempty.mpr ⟨A r i⟩
    omega⟩
  simp only [Nat.add_sub_cancel] at hsum
  nlinarith

/-- `δ_ij(r) ≤ e_i(r_i)`. -/
theorem pair_le_col {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {i j : Fin k} (hij : i ≠ j) (r : Fin N) :
    pairExcess A {i, j} r ≤ colExcess A i (A r i) := by
  have h := pair_add_le_col hA hk hij r
  have h' : (agreeCount A {i, j} r : ℤ) + (q : ℤ) * q ≤ (colCount A i (A r i) : ℤ) + q := by
    exact_mod_cast h
  unfold pairExcess colExcess
  nlinarith

/-- `m_J(r) ≤ e_i(r_i)` for `|J| = 3`, `i ∈ J` ((2.3) with `δ ≤ e`). -/
theorem triple_le_col {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {J : Finset (Fin k)} (hJ : J.card = 3) {i : Fin k} (hi : i ∈ J) (r : Fin N) :
    tripleExcess A J r ≤ colExcess A i (A r i) := by
  obtain ⟨j, hj⟩ : (J.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi, hJ]
    norm_num
  obtain ⟨hji, hjJ⟩ := mem_erase.mp hj
  have he : ({i, j} : Finset (Fin k)) ∈ J.powersetCard 2 := by
    rw [mem_powersetCard, card_pair (Ne.symm hji)]
    exact ⟨insert_subset hi (singleton_subset_iff.mpr hjJ), rfl⟩
  exact (triple_le_pair hA hJ he r).trans (pair_le_col hA hk (Ne.symm hji) r)

/-- `e_i(r_i) ≥ 0`. -/
theorem col_nonneg {A : Fin N → Fin (q + 2) → Fin q} (hA : IsCoveringArray N 3 (q + 2) q A)
    (hq : 1 ≤ q) (i : Fin (q + 2)) (r : Fin N) : (0 : ℚ) ≤ ((colExcess A i (A r i) : ℤ) : ℚ) := by
  have h : q ^ 2 ≤ (univ.filter fun s => A s i = A r i).card :=
    K3Coupling.sq_le_colCount hA (show 3 ≤ q + 2 by omega) i (A r i)
  unfold colExcess colCount
  push_cast
  have : ((q : ℚ)) ^ 2 ≤ ((univ.filter fun s => A s i = A r i).card : ℚ) := by exact_mod_cast h
  linarith

/-- The triangles of a set `E` of pairs through a vertex `i` are at most `|E|`. -/
theorem card_triangles_through_le {k : ℕ} (E : Finset (Finset (Fin k))) (i : Fin k) :
    ((((univ : Finset (Fin k)).powersetCard 3).filter fun J => J.powersetCard 2 ⊆ E).filter
      fun J => i ∈ J).card ≤ E.card := by
  refine card_le_card_of_injOn (fun J => J.erase i) ?_ ?_
  · intro J hJ
    have hJ' := mem_coe.mp hJ
    simp only [mem_filter, mem_powersetCard] at hJ'
    obtain ⟨⟨⟨-, hJ3⟩, hJE⟩, hiJ⟩ := hJ'
    apply hJE
    rw [mem_powersetCard, card_erase_of_mem hiJ, hJ3]
    exact ⟨erase_subset _ _, rfl⟩
  · intro J₁ hJ₁ J₂ hJ₂ h
    have hi₁ := (mem_filter.mp (mem_coe.mp hJ₁)).2
    have hi₂ := (mem_filter.mp (mem_coe.mp hJ₂)).2
    have h' : J₁.erase i = J₂.erase i := h
    rw [← insert_erase hi₁, ← insert_erase hi₂, h']

theorem sum_mem_eq_sum_ite_q {k : ℕ} (J : Finset (Fin k)) (x : Fin k → ℚ) :
    ∑ i ∈ J, x i = ∑ i, if i ∈ J then x i else 0 := by
  rw [sum_ite_mem, univ_inter]

/-- **(M7)** for one row. -/
theorem rowLargeBound_row (hq : 1 ≤ q) {A : Fin N → Fin (q + 2) → Fin q}
    (hA : IsCoveringArray N 3 (q + 2) q A) (b : ℚ) (hb : 0 ≤ b) (r : Fin N) :
    3 * hLarge A b r ≤ ((rowS A r : ℤ) : ℚ) * (rowHb A b r : ℚ) := by
  have hk : 3 ≤ q + 2 := by omega
  set E := ((univ : Finset (Fin (q + 2))).powersetCard 2).filter
    fun e => b < ((pairExcess A e r : ℤ) : ℚ) with hE
  set Tri := ((univ : Finset (Fin (q + 2))).powersetCard 3).filter
    fun J => J.powersetCard 2 ⊆ E with hTri
  set x : Fin (q + 2) → ℚ := fun i => ((colExcess A i (A r i) : ℤ) : ℚ) with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => col_nonneg hA hq i r
  -- step 1: summand by summand
  have h1 : 3 * hLarge A b r ≤ ∑ J ∈ Tri, ∑ i ∈ J, x i := by
    unfold hLarge
    rw [mul_sum, hTri, sum_filter]
    refine sum_le_sum fun J hJ => ?_
    have hJ3 := (mem_powersetCard.mp hJ).2
    have hsum0 : 0 ≤ ∑ i ∈ J, x i := sum_nonneg fun i _ => hx0 i
    by_cases hm : b < ((tripleExcess A J r : ℤ) : ℚ)
    · have hT : J.powersetCard 2 ⊆ E := by
        intro e he
        have he2 : e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2 :=
          mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
        refine mem_filter.mpr ⟨he2, ?_⟩
        have := triple_le_pair hA hJ3 he r
        have : ((tripleExcess A J r : ℤ) : ℚ) ≤ ((pairExcess A e r : ℤ) : ℚ) := by
          exact_mod_cast this
        linarith
      simp only [hT, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      have hle : ∀ i ∈ J, ((tripleExcess A J r : ℤ) : ℚ) ≤ x i := fun i hi => by
        have := triple_le_col hA hk hJ3 hi r
        show ((tripleExcess A J r : ℤ) : ℚ) ≤ ((colExcess A i (A r i) : ℤ) : ℚ)
        exact_mod_cast this
      have := sum_le_sum hle
      rw [sum_const, hJ3, nsmul_eq_mul] at this
      push_cast at this
      linarith
    · rw [max_eq_right (by linarith)]
      split_ifs
      · linarith
      · norm_num
  -- step 2: exchange the sums
  have h2 : ∑ J ∈ Tri, ∑ i ∈ J, x i
      = ∑ i, x i * ((Tri.filter fun J => i ∈ J).card : ℚ) := by
    simp only [sum_mem_eq_sum_ite_q _ x]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- step 3: `t_i ≤ h_b`
  have h3 : ∑ i, x i * ((Tri.filter fun J => i ∈ J).card : ℚ) ≤ ∑ i, x i * (rowHb A b r : ℚ) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx0 i)
    have := card_triangles_through_le E i
    have hHb : rowHb A b r = E.card := rfl
    rw [hHb]
    exact_mod_cast this
  have hS : ((rowS A r : ℤ) : ℚ) = ∑ i, x i := by
    unfold rowS
    push_cast
    rfl
  rw [hS, sum_mul]
  linarith

end M7

end Can464.K3Fin
