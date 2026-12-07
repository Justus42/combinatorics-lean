/-
Proofs of `SplitIdentity`, `SmallBound` ((7.1)), `LargeBound` ((7.2)), `Budgets` ((2.5), (7.3)) and
`K3FinBound` (K3-fin) of `K3FinChallenge.lean` (Glieder 8–10 of `docs/fernziel/K3_LEAN_MACHBARKEIT.md`;
source `R1_KOPPLUNG_SUPERLINEAR.md` §2, §7), commissioned by `Justus42/covering-arrays-theory`,
`docs/fernziel/AUFTRAG_LEAN_K3_STUFE_B.md`. Builds on stage A (`K3CouplingChain.lean`: strength-3
counts, coupling (4.1)) and on (W), (6.1) (`K3FinTriangle.lean`).

Route:
* (2.3) for a row: `m_J(r) ≤ δ_e(r)` for a pair `e ⊆ J` (`triple_le_pair`), `δ_e(r) ≥ 0`
  (`pair_nonneg`), `0 ≤ m_J(r) ≤ d` (`triple_nonneg`, `triple_le_d`).
* (7.1): (W) with `w_e = min(δ_e(r), b)`, `u_J = min(m_J(r), b)`, `𝒯 = 𝒯_r` (`smallBound`).
* (7.2): a summand of `H_groß` is positive only on a triangle of the graph `{e : δ_e(r) > b}` and is
  at most `d`; then (6.1) (`largeBound`).
* Budgets: every sum over rows of a function of the projection to a set of columns is a sum over
  the symbols of that projection, weighted with their multiplicities (`sum_fiber`); then the
  pointwise inequalities of §2.1 and §7.2 (`budgets`).
* K3-fin: Markov for the three exceptional sets (`markov`), on the good set `G`
  `H_klein ≤ Y` (from (7.1) and `9ε⁴Y³ ≥ 2B_b³B_R`), `H_groß ≥ L` (from (4.1)), so
  `8 d² h_b³ ≥ 36 L²` (from (7.2)); with the minimum `m` of `h_b` on `G`,
  `N C_b ≥ Σ_r h_b ≥ |G| m ≥ (1 − 3ε) N m`, cubed (`k3FinBound`).
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K3FinTriangle
public import Can464.K3CouplingChallenge
public import Can464.K3CouplingChain

@[expose] public section

namespace Can464.K3Fin

open Finset

/-! ### Bridges to stage A -/

theorem isCoveringArray_iff_coupling (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    IsCoveringArray N t k q A ↔ K3Coupling.IsCoveringArray N t k q A :=
  Iff.rfl

theorem rowH_eq {N k q : ℕ} (A : Fin N → Fin k → Fin q) (r : Fin N) :
    rowH A r = K3Coupling.rowH A r := rfl

theorem rowS_eq {N k q : ℕ} (A : Fin N → Fin k → Fin q) (r : Fin N) :
    rowS A r = K3Coupling.rowS A r := rfl

theorem colCount_eq {N k q : ℕ} (A : Fin N → Fin k → Fin q) (i : Fin k) (a : Fin q) :
    colCount A i a = K3Coupling.colCount A i a := rfl

/-! ### Fibers -/

section Fibers

variable {N : ℕ}

/-- A sum over rows of a function of a projection `g` is a sum over the values of `g`, weighted by
their multiplicities. -/
theorem sum_fiber {β : Type*} [Fintype β] [DecidableEq β] (g : Fin N → β) (F : β → ℚ) :
    ∑ r, F (g r) = ∑ u, ((univ.filter fun s => g s = u).card : ℚ) * F u := by
  rw [← Finset.sum_fiberwise univ g (fun r => F (g r))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2], sum_const, nsmul_eq_mul]

theorem sum_card_fiber {β : Type*} [Fintype β] [DecidableEq β] (g : Fin N → β) :
    ∑ u, ((univ.filter fun s => g s = u).card : ℚ) = N := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := (univ : Finset β))
    (f := g) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

end Fibers

/-! ### Row counts from strength 3 -/

section Counts

variable {N q : ℕ}

theorem agreeCount_pair {k : ℕ} (A : Fin N → Fin k → Fin q) (i j : Fin k) (r : Fin N) :
    agreeCount A {i, j} r
      = (univ.filter fun s => (A s i, A s j) = (A r i, A r j)).card := by
  unfold agreeCount
  congr 1
  ext s
  simp [Prod.ext_iff]

theorem agreeCount_triple {k : ℕ} (A : Fin N → Fin k → Fin q) (a b c : Fin k) (r : Fin N) :
    agreeCount A {a, b, c} r
      = (univ.filter fun s => (A s a, A s b, A s c) = (A r a, A r b, A r c)).card := by
  unfold agreeCount
  congr 1
  ext s
  simp [Prod.ext_iff]

theorem one_le_agreeCount {k : ℕ} (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) :
    1 ≤ agreeCount A J r :=
  card_pos.mpr ⟨r, by simp⟩

/-- `m_J(r) ≥ 0`. -/
theorem triple_nonneg {k : ℕ} (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) :
    0 ≤ tripleExcess A J r := by
  have := one_le_agreeCount A J r
  unfold tripleExcess
  omega

/-- (2.3) for a row: with three distinct columns `i, j, l`,
`n_{ijl}(r) + q ≤ n_{ij}(r) + 1`, i.e. `m_{ijl}(r) ≤ δ_{ij}(r)`; in particular `δ_{ij}(r) ≥ 0`. -/
theorem agree_insert_add_le {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (r : Fin N) :
    agreeCount A (insert l {i, j}) r + q ≤ agreeCount A {i, j} r + 1 := by
  have hfib := card_eq_sum_card_fiberwise (f := fun s => A s l)
    (s := univ.filter fun s => ∀ c ∈ ({i, j} : Finset (Fin k)), A s c = A r c)
    (t := (univ : Finset (Fin q))) (fun _ _ => mem_univ _)
  unfold agreeCount
  rw [hfib, ← add_sum_erase _ _ (mem_univ (A r l))]
  have hfirst : ((univ.filter fun s => ∀ c ∈ ({i, j} : Finset (Fin k)), A s c = A r c).filter
      fun s => A s l = A r l) = univ.filter fun s => ∀ c ∈ insert l ({i, j} : Finset (Fin k)), A s c = A r c := by
    rw [filter_filter]
    congr 1
    ext s
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    tauto
  rw [hfirst]
  have hrest : ∀ c ∈ (univ : Finset (Fin q)).erase (A r l),
      1 ≤ ((univ.filter fun s => ∀ c ∈ ({i, j} : Finset (Fin k)), A s c = A r c).filter
        fun s => A s l = c).card := by
    intro c _
    obtain ⟨s, hs1, hs2, hs3⟩ := K3Coupling.exists_row3 hA hij hil hjl (A r i) (A r j) c
    exact card_pos.mpr ⟨s, by simp [hs1, hs2, hs3]⟩
  have hsum := sum_le_sum hrest
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  have hq : 1 ≤ q := Fin.pos_iff_nonempty.mpr ⟨A r i⟩
  omega

theorem pair_of_mem {k : ℕ} {e : Finset (Fin k)} (he : e ∈ (univ : Finset (Fin k)).powersetCard 2) :
    ∃ i j, i ≠ j ∧ e = {i, j} := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  exact ⟨i, j, hij, rfl⟩

/-- `δ_e(r) ≥ 0` for every pair `e` of columns. -/
theorem pair_nonneg {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {e : Finset (Fin k)} (he : e ∈ (univ : Finset (Fin k)).powersetCard 2)
    (r : Fin N) : 0 ≤ pairExcess A e r := by
  obtain ⟨i, j, hij, rfl⟩ := pair_of_mem he
  obtain ⟨l, hli, hlj⟩ := K3Coupling.exists_third hk i j
  have h := agree_insert_add_le hA hij (Ne.symm hli) (Ne.symm hlj) r
  have h1 := one_le_agreeCount A (insert l {i, j}) r
  unfold pairExcess
  omega

/-- (2.3) for a row: `m_J(r) ≤ δ_e(r)` for every pair `e ⊆ J`, `|J| = 3`. -/
theorem triple_le_pair {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    {J : Finset (Fin k)} (hJ : J.card = 3) {e : Finset (Fin k)} (he : e ∈ J.powersetCard 2)
    (r : Fin N) : tripleExcess A J r ≤ pairExcess A e r := by
  obtain ⟨heJ, hec⟩ := mem_powersetCard.mp he
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hec
  obtain ⟨l, hl⟩ : (J \ {i, j}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset heJ, hJ, hec]
    omega
  obtain ⟨hlJ, hlij⟩ := mem_sdiff.mp hl
  simp only [mem_insert, mem_singleton, not_or] at hlij
  have hJeq : insert l {i, j} = J := by
    refine Finset.eq_of_subset_of_card_le (insert_subset hlJ heJ) ?_
    rw [hJ, card_insert_of_notMem (by simp [hlij.1, hlij.2]), card_pair hij]
  have h := agree_insert_add_le hA hij (Ne.symm hlij.1) (Ne.symm hlij.2) r
  rw [hJeq] at h
  unfold tripleExcess pairExcess
  omega

/-- `N ≥ 1`. -/
theorem N_pos {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A) (hk : 3 ≤ k)
    (hq : 1 ≤ q) : 0 < N := by
  obtain ⟨a, b, -⟩ := K3Coupling.exists_third hk ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨c, -, -⟩ := K3Coupling.exists_third hk ⟨0, by omega⟩ ⟨0, by omega⟩
  have hT : ∃ T : Finset (Fin k), T.card = 3 := by
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin k)))
      (n := 3) (by rw [card_univ, Fintype.card_fin]; exact hk)
    exact ⟨T, hT⟩
  obtain ⟨T, hT⟩ := hT
  obtain ⟨s, -⟩ := hA T hT (fun _ => ⟨0, hq⟩)
  exact Fin.pos s

/-- `d = N − q³ ≥ 0`. -/
theorem excessD_nonneg (hq : 1 ≤ q) {A : Fin N → Fin (q + 2) → Fin q}
    (hA : IsCoveringArray N 3 (q + 2) q A) : 0 ≤ excessD q N := by
  have hsum : ∑ a, (K3Coupling.colCount A 0 a : ℚ) = N := by
    have := sum_card_fiber (fun s => A s (0 : Fin (q + 2)))
    exact this
  have hle : ∀ a, ((q : ℚ) ^ 2) ≤ (K3Coupling.colCount A 0 a : ℚ) := by
    intro a
    have := K3Coupling.sq_le_colCount hA (show 3 ≤ q + 2 by omega) 0 a
    exact_mod_cast this
  have := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin q))) => hle a
  rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold excessD
  nlinarith

/-- `m_J(r) ≤ d` for `|J| = 3`: the other `q³ − 1` symbol triples on `J` each need a row. -/
theorem triple_le_d {A : Fin N → Fin (q + 2) → Fin q} (hA : IsCoveringArray N 3 (q + 2) q A)
    {J : Finset (Fin (q + 2))} (hJ : J.card = 3) (r : Fin N) :
    ((tripleExcess A J r : ℤ) : ℚ) ≤ excessD q N := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hJ
  set g : Fin N → Fin q × Fin q × Fin q := fun s => (A s a, A s b, A s c)
  have hN := sum_card_fiber g
  have hge : ∀ u, (1 : ℚ) ≤ ((univ.filter fun s => g s = u).card : ℚ) := by
    intro u
    obtain ⟨s, h1, h2, h3⟩ := K3Coupling.exists_row3 hA hab hac hbc u.1 u.2.1 u.2.2
    have : 1 ≤ (univ.filter fun s => g s = u).card :=
      card_pos.mpr ⟨s, by simp [g, h1, h2, h3]⟩
    exact_mod_cast this
  rw [← add_sum_erase _ _ (mem_univ (g r))] at hN
  have hrest := sum_le_sum fun u (hu : u ∈ (univ : Finset (Fin q × Fin q × Fin q)).erase (g r)) =>
    hge u
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ] at hrest
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one] at hrest
  have hq3 : 1 ≤ q * (q * q) := by
    have : 1 ≤ q := Fin.pos_iff_nonempty.mpr ⟨A r a⟩
    nlinarith
  push_cast [hq3] at hrest
  unfold tripleExcess excessD
  rw [agreeCount_triple]
  push_cast
  have : ((univ.filter fun s => g s = g r).card : ℚ)
      = ((univ.filter fun s => (A s a, A s b, A s c) = (A r a, A r b, A r c)).card : ℚ) := rfl
  nlinarith

end Counts

/-! ### Decomposition, (7.1), (7.2) -/

/-- **Decomposition** (statement `SplitIdentity`). -/
theorem splitIdentity : SplitIdentity := by
  intro N k q A b r
  unfold rowH hSmall hLarge
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  set x := ((tripleExcess A J r : ℤ) : ℚ)
  rcases le_total x b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- **(7.1)** (statement `SmallBound`). -/
theorem smallBound : SmallBound := by
  intro q N hq A hA b hb r
  set T := ((univ : Finset (Fin (q + 2))).powersetCard 3).filter fun J => 0 < tripleExcess A J r
  have hk : 3 ≤ q + 2 := by omega
  have h := weightedTriangle (q + 2) (fun e => min ((pairExcess A e r : ℤ) : ℚ) b) T
    (fun J => min ((tripleExcess A J r : ℤ) : ℚ) b)
    (fun e he => le_min (by exact_mod_cast pair_nonneg hA hk he r) hb)
    (filter_subset _ _)
    (fun J _ => le_min (by exact_mod_cast triple_nonneg A J r) hb)
    (fun J hJ e he => by
      have hJ3 := (mem_powersetCard.mp (mem_filter.mp hJ).1).2
      exact min_le_min_right b (by exact_mod_cast triple_le_pair hA hJ3 he r))
  have hS : hSmall A b r = ∑ J ∈ T, min ((tripleExcess A J r : ℤ) : ℚ) b := by
    unfold hSmall
    rw [Finset.sum_filter_of_ne]
    intro J _ hne
    by_contra hpos
    have h0 : tripleExcess A J r = 0 := le_antisymm (not_lt.mp hpos) (triple_nonneg A J r)
    rw [h0, Int.cast_zero, min_eq_left hb] at hne
    exact hne rfl
  rw [hS]
  exact h

/-- **(7.2)** (statement `LargeBound`). -/
theorem largeBound : LargeBound := by
  intro q N hq A hA b hb r
  set E := ((univ : Finset (Fin (q + 2))).powersetCard 2).filter
    fun e => b < ((pairExcess A e r : ℤ) : ℚ)
  set Tri := ((univ : Finset (Fin (q + 2))).powersetCard 3).filter
    fun J => J.powersetCard 2 ⊆ E
  have htc := triangleCount (q + 2) E (filter_subset _ _)
  have hd := excessD_nonneg hq hA
  -- `H_groß ≤ d · t`
  have hle : hLarge A b r ≤ excessD q N * (Tri.card : ℚ) := by
    unfold hLarge
    calc ∑ J ∈ (univ : Finset (Fin (q + 2))).powersetCard 3,
          max (((tripleExcess A J r : ℤ) : ℚ) - b) 0
        ≤ ∑ J ∈ (univ : Finset (Fin (q + 2))).powersetCard 3,
            (if J ∈ Tri then excessD q N else 0) := by
          refine sum_le_sum fun J hJ => ?_
          have hJ3 := (mem_powersetCard.mp hJ).2
          by_cases hm : b < ((tripleExcess A J r : ℤ) : ℚ)
          · have hT : J ∈ Tri := by
              refine mem_filter.mpr ⟨hJ, fun e he => ?_⟩
              have he2 : e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2 :=
                mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
              refine mem_filter.mpr ⟨he2, ?_⟩
              have := triple_le_pair hA hJ3 he r
              have : ((tripleExcess A J r : ℤ) : ℚ) ≤ ((pairExcess A e r : ℤ) : ℚ) := by
                exact_mod_cast this
              linarith
            simp only [hT, ↓reduceIte]
            rw [max_eq_left (by linarith)]
            have := triple_le_d hA hJ3 r
            linarith
          · rw [max_eq_right (by linarith)]
            split_ifs
            · exact hd
            · exact le_refl 0
      _ = excessD q N * (Tri.card : ℚ) := by
          rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext J
          simp only [mem_filter, Tri]
          tauto
  have h0 : 0 ≤ hLarge A b r := sum_nonneg fun J _ => le_max_right _ _
  have htc' : 36 * (Tri.card : ℚ) ^ 2 ≤ 8 * (E.card : ℚ) ^ 3 := by exact_mod_cast htc
  have hsq : hLarge A b r ^ 2 ≤ (excessD q N * (Tri.card : ℚ)) ^ 2 :=
    pow_le_pow_left₀ h0 hle 2
  have hHb : (rowHb A b r : ℚ) = (E.card : ℚ) := rfl
  rw [hHb]
  calc 36 * hLarge A b r ^ 2 ≤ 36 * (excessD q N * (Tri.card : ℚ)) ^ 2 := by linarith
    _ = excessD q N ^ 2 * (36 * (Tri.card : ℚ) ^ 2) := by ring
    _ ≤ excessD q N ^ 2 * (8 * (E.card : ℚ) ^ 3) :=
        mul_le_mul_of_nonneg_left htc' (sq_nonneg _)
    _ = 8 * excessD q N ^ 2 * (E.card : ℚ) ^ 3 := by ring

/-! ### Budgets (2.5), (7.3) -/

section Budgets

variable {N q : ℕ}

/-- A fiber bound: if every symbol of the projection `g` occurs at least `m` times and
`(m + x) F(x) ≤ c x` for all integers `x ≥ 0`, then `Σ_r F(n(g r) − m) ≤ c (N − m |β|)`. -/
theorem fiber_bound {β : Type*} [Fintype β] [DecidableEq β] (g : Fin N → β) (m : ℕ)
    (hm : ∀ u, m ≤ (univ.filter fun s => g s = u).card) (F : ℤ → ℚ) (c : ℚ)
    (hF : ∀ x : ℤ, 0 ≤ x → ((m : ℚ) + x) * F x ≤ c * x) :
    ∑ r, F (((univ.filter fun s => g s = g r).card : ℤ) - m)
      ≤ c * ((N : ℚ) - m * Fintype.card β) := by
  rw [sum_fiber g (fun u => F (((univ.filter fun s => g s = u).card : ℤ) - m))]
  have hN := sum_card_fiber g
  calc ∑ u, ((univ.filter fun s => g s = u).card : ℚ)
        * F (((univ.filter fun s => g s = u).card : ℤ) - m)
      ≤ ∑ u, c * (((univ.filter fun s => g s = u).card : ℚ) - m) := by
        refine sum_le_sum fun u _ => ?_
        set n := (univ.filter fun s => g s = u).card
        have hmn := hm u
        set x : ℤ := (n : ℤ) - m with hx
        have h := hF x (by omega)
        have hnx : (n : ℚ) = (m : ℚ) + (x : ℚ) := by
          rw [hx]
          push_cast
          ring
        have h2 : c * ((n : ℚ) - m) = c * x := by
          rw [hnx]
          ring
        rw [h2, hnx]
        exact h
    _ = c * ((N : ℚ) - m * Fintype.card β) := by
        rw [← mul_sum, sum_sub_distrib, hN, sum_const, card_univ, nsmul_eq_mul]
        ring

/-- (2.5) for one column: `Σ_r e_i(r_i) = Σ_a n_i(a) e_i(a) ≤ q² d + d²`. -/
theorem sum_colExcess_le {A : Fin N → Fin (q + 2) → Fin q}
    (hA : IsCoveringArray N 3 (q + 2) q A) (hq : 1 ≤ q) (i : Fin (q + 2)) :
    ∑ r, ((colExcess A i (A r i) : ℤ) : ℚ)
      ≤ (q : ℚ) ^ 2 * excessD q N + excessD q N ^ 2 := by
  have h1 := sum_fiber (fun s => A s i) (fun a => ((colExcess A i a : ℤ) : ℚ))
  have hN := sum_card_fiber (fun s => A s i)
  set x : Fin q → ℚ := fun a => ((univ.filter fun s => A s i = a).card : ℚ) - (q : ℚ) ^ 2
    with hx
  have hx0 : ∀ a ∈ (univ : Finset (Fin q)), 0 ≤ x a := by
    intro a _
    have h : q ^ 2 ≤ (univ.filter fun s => A s i = a).card :=
      K3Coupling.sq_le_colCount hA (show 3 ≤ q + 2 by omega) i a
    simp only [hx, sub_nonneg]
    exact_mod_cast h
  have hsx : ∑ a, x a = excessD q N := by
    simp only [hx, sum_sub_distrib, hN, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold excessD
    ring
  have hsq := sum_sq_le_sq_sum_of_nonneg hx0
  rw [hsx] at hsq
  rw [h1]
  calc ∑ a, ((univ.filter fun s => A s i = a).card : ℚ) * ((colExcess A i a : ℤ) : ℚ)
      = ∑ a, ((q : ℚ) ^ 2 * x a + x a ^ 2) := by
        refine sum_congr rfl fun a _ => ?_
        simp only [hx, colExcess, colCount]
        push_cast
        ring
    _ ≤ (q : ℚ) ^ 2 * excessD q N + excessD q N ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, hsx]
        linarith

/-- (7.3) for one pair of columns: if `(q + x) F(x) ≤ c x` for all integers `x ≥ 0`, then
`Σ_r F(δ_e(r)) ≤ c d`. -/
theorem sum_pair_le {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    (hk : 3 ≤ k) {e : Finset (Fin k)} (he : e ∈ (univ : Finset (Fin k)).powersetCard 2)
    (F : ℤ → ℚ) (c : ℚ) (hF : ∀ x : ℤ, 0 ≤ x → ((q : ℚ) + x) * F x ≤ c * x) :
    ∑ r, F (pairExcess A e r) ≤ c * excessD q N := by
  obtain ⟨i, j, hij, rfl⟩ := pair_of_mem he
  have h := fiber_bound (fun s => (A s i, A s j)) q (fun u => by
      have h' := K3Coupling.q_le_pairCount hA hk hij u.1 u.2
      unfold K3Coupling.pairCount at h'
      have hset : (univ.filter fun s => (A s i, A s j) = u)
          = univ.filter fun s => A s i = u.1 ∧ A s j = u.2 := by
        ext s
        simp [Prod.ext_iff]
      rw [hset]
      exact h') F c hF
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have heq : ∀ r, pairExcess A {i, j} r
      = (((univ.filter fun s => (A s i, A s j) = (A r i, A r j)).card : ℤ) - q) := by
    intro r
    unfold pairExcess
    rw [agreeCount_pair]
  simp only [heq]
  refine h.trans (le_of_eq ?_)
  unfold excessD
  push_cast
  ring

/-- (7.3) for one set of three columns: if `(1 + x) F(x) ≤ c x` for all integers `x ≥ 0`, then
`Σ_r F(m_J(r)) ≤ c d`. -/
theorem sum_triple_le {k : ℕ} {A : Fin N → Fin k → Fin q} (hA : IsCoveringArray N 3 k q A)
    {J : Finset (Fin k)} (hJ : J ∈ (univ : Finset (Fin k)).powersetCard 3)
    (F : ℤ → ℚ) (c : ℚ) (hF : ∀ x : ℤ, 0 ≤ x → ((1 : ℚ) + x) * F x ≤ c * x) :
    ∑ r, F (tripleExcess A J r) ≤ c * excessD q N := by
  obtain ⟨a, b, c', hab, hac, hbc, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hJ).2
  have h := fiber_bound (fun s => (A s a, A s b, A s c')) 1 (fun u => by
      obtain ⟨s, h1, h2, h3⟩ := K3Coupling.exists_row3 hA hab hac hbc u.1 u.2.1 u.2.2
      exact card_pos.mpr ⟨s, by simp [h1, h2, h3]⟩) F c
    (fun x hx => by
      have := hF x hx
      push_cast
      exact this)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have heq : ∀ r, tripleExcess A {a, b, c'} r
      = (((univ.filter fun s => (A s a, A s b, A s c') = (A r a, A r b, A r c')).card : ℤ)
        - ((1 : ℕ) : ℤ)) := by
    intro r
    unfold tripleExcess
    rw [agreeCount_triple]
    push_cast
    rfl
  simp only [heq]
  refine h.trans (le_of_eq ?_)
  unfold excessD
  push_cast
  ring

end Budgets

/-- **Budgets (2.5), (7.3)** (statement `Budgets`). -/
theorem budgets : Budgets := by
  intro q N hq A hA b hb
  have hk : 3 ≤ q + 2 := by omega
  have hN : (0 : ℚ) < N := by exact_mod_cast N_pos hA hk hq
  have hd := excessD_nonneg hq hA
  have hNdiv : ∀ x : ℚ, (N : ℚ) * (x / N) = x := fun x => by field_simp
  have hP2 : (((univ : Finset (Fin (q + 2))).powersetCard 2).card : ℚ)
      = (((q + 2).choose 2 : ℕ) : ℚ) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hP3 : (((univ : Finset (Fin (q + 2))).powersetCard 3).card : ℚ)
      = (((q + 2).choose 3 : ℕ) : ℚ) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `Σ_r S(r) ≤ N B_S`
    have hsw : ∑ r, ((rowS A r : ℤ) : ℚ) = ∑ i, ∑ r, ((colExcess A i (A r i) : ℤ) : ℚ) := by
      unfold rowS
      push_cast
      exact sum_comm
    rw [hsw]
    calc ∑ i, ∑ r, ((colExcess A i (A r i) : ℤ) : ℚ)
        ≤ ∑ _i : Fin (q + 2), ((q : ℚ) ^ 2 * excessD q N + excessD q N ^ 2) :=
          sum_le_sum fun i _ => sum_colExcess_le hA hq i
      _ = (N : ℚ) * budgetS q N := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold budgetS
          rw [hNdiv]
          push_cast
          ring
  · -- `Σ_r R(r) ≤ N B_R`
    have hsw : ∑ r, (rowR A r : ℚ) = ∑ J ∈ (univ : Finset (Fin (q + 2))).powersetCard 3,
        ∑ r, (fun x : ℤ => if 0 < x then (1 : ℚ) else 0) (tripleExcess A J r) := by
      unfold rowR
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_comm
    rw [hsw]
    calc _ ≤ ∑ _J ∈ (univ : Finset (Fin (q + 2))).powersetCard 3, 2 * excessD q N :=
          sum_le_sum fun J hJ => sum_triple_le hA hJ (fun x : ℤ => if 0 < x then (1 : ℚ) else 0) 2 fun x hx => by
            split_ifs with h
            · have : (1 : ℚ) ≤ x := by exact_mod_cast (show (1 : ℤ) ≤ x by omega)
              linarith
            · have : (0 : ℚ) ≤ x := by exact_mod_cast hx
              linarith
      _ = (N : ℚ) * budgetR q N := by
          rw [sum_const, nsmul_eq_mul, hP3]
          unfold budgetR
          rw [hNdiv]
          ring
  · -- `Σ_r P_b(r) ≤ N B_b`
    have hsw : ∑ r, rowPb A b r = ∑ e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2,
        ∑ r, (fun x : ℤ => min (x : ℚ) b) (pairExcess A e r) := by
      unfold rowPb
      exact sum_comm
    rw [hsw]
    calc _ ≤ ∑ _e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2,
          ((q : ℚ) + b) * excessD q N :=
          sum_le_sum fun e he => sum_pair_le hA hk he (fun x : ℤ => min (x : ℚ) b)
            ((q : ℚ) + b) fun x hx => by
            have hx' : (0 : ℚ) ≤ x := by exact_mod_cast hx
            have hq' : (0 : ℚ) ≤ q := Nat.cast_nonneg q
            rcases le_total (x : ℚ) b with h | h
            · rw [min_eq_left h]
              nlinarith
            · rw [min_eq_right h]
              nlinarith
      _ = (N : ℚ) * budgetB q N b := by
          rw [sum_const, nsmul_eq_mul, hP2]
          unfold budgetB
          rw [hNdiv]
          ring
  · -- `Σ_r h_b(r) ≤ N C_b`
    have hsw : ∑ r, (rowHb A b r : ℚ) = ∑ e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2,
        ∑ r, (fun x : ℤ => if b < (x : ℚ) then (1 : ℚ) else 0) (pairExcess A e r) := by
      unfold rowHb
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_comm
    rw [hsw]
    calc _ ≤ ∑ _e ∈ (univ : Finset (Fin (q + 2))).powersetCard 2,
          (1 + (q : ℚ) / b) * excessD q N :=
          sum_le_sum fun e he => sum_pair_le hA hk he
            (fun x : ℤ => if b < (x : ℚ) then (1 : ℚ) else 0) (1 + (q : ℚ) / b) fun x hx => by
            have hx' : (0 : ℚ) ≤ x := by exact_mod_cast hx
            have hq' : (0 : ℚ) ≤ q := Nat.cast_nonneg q
            have hqb : (0 : ℚ) ≤ q / b := div_nonneg hq' hb.le
            split_ifs with h
            · have h1 : (q : ℚ) ≤ q / b * x := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hb]
                nlinarith
              nlinarith
            · nlinarith
      _ = (N : ℚ) * budgetC q N b := by
          rw [sum_const, nsmul_eq_mul, hP2]
          unfold budgetC
          rw [hNdiv]
          ring

/-! ### K3-fin -/

/-- Markov: for `x ≥ 0` with `Σ_r x_r ≤ N B` and `ε > 0`, `#{r : x_r > B/ε} ≤ ε N`. -/
theorem markov {N : ℕ} (x : Fin N → ℚ) (hx : ∀ r, 0 ≤ x r) (B ε : ℚ) (hε : 0 < ε)
    (hN : (0 : ℚ) < N) (hs : ∑ r, x r ≤ N * B) :
    ((univ.filter fun r => B / ε < x r).card : ℚ) ≤ ε * N := by
  have hsum0 : 0 ≤ ∑ r, x r := sum_nonneg fun r _ => hx r
  have hB : 0 ≤ B := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hN h
    linarith
  set E := univ.filter fun r => B / ε < x r
  have hE : (E.card : ℚ) * (B / ε) ≤ N * B := by
    have h1 := card_nsmul_le_sum E x (B / ε) fun r hr => (mem_filter.mp hr).2.le
    have h2 : ∑ r ∈ E, x r ≤ ∑ r, x r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => hx r
    rw [nsmul_eq_mul] at h1
    linarith
  rcases hB.lt_or_eq with hB | hB
  · rw [mul_div_assoc', div_le_iff₀ hε] at hE
    by_contra h
    push Not at h
    nlinarith
  · have : E = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      have h1 := (mem_filter.mp hr).2
      have h2 : x r ≤ ∑ r, x r := single_le_sum (fun r _ => hx r) (mem_univ r)
      rw [← hB, zero_div] at h1
      rw [← hB, mul_zero] at hs
      linarith
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- **K3-fin**, version (b) (statement `K3FinBound`). -/
theorem k3FinBound : K3FinBound := by
  intro q N hq3 hodd A hA ε b Y hε hε3 hb hY hBY hL
  have hq : 1 ≤ q := by omega
  have hk : 3 ≤ q + 2 := by omega
  have hN : (0 : ℚ) < N := by exact_mod_cast N_pos hA hk hq
  have hd := excessD_nonneg hq hA
  obtain ⟨hbS, hbR, hbB, hbC⟩ := budgets q N hq A hA b hb
  set L := marginL q N ε Y with hLdef
  set BS := budgetS q N
  set BR := budgetR q N
  set BB := budgetB q N b
  set CB := budgetC q N b
  set d := excessD q N
  -- the row quantities are nonnegative
  have hS0 : ∀ r, (0 : ℚ) ≤ ((rowS A r : ℤ) : ℚ) := by
    intro r
    unfold rowS
    push_cast
    refine sum_nonneg fun i _ => ?_
    have h : q ^ 2 ≤ (univ.filter fun s => A s i = A r i).card :=
      K3Coupling.sq_le_colCount hA hk i (A r i)
    unfold colExcess colCount
    push_cast
    have : ((q : ℚ)) ^ 2 ≤ ((univ.filter fun s => A s i = A r i).card : ℚ) := by
      exact_mod_cast h
    linarith
  have hP0 : ∀ r, 0 ≤ rowPb A b r := fun r =>
    sum_nonneg fun e he => le_min (by exact_mod_cast pair_nonneg hA hk he r) hb.le
  -- Markov for the three exceptional sets
  have mS := markov (fun r => ((rowS A r : ℤ) : ℚ)) hS0 BS ε hε hN hbS
  have mR := markov (fun r => (rowR A r : ℚ)) (fun r => Nat.cast_nonneg _) BR ε hε hN hbR
  have mP := markov (fun r => rowPb A b r) hP0 BB ε hε hN hbB
  -- the good set
  set G := univ.filter fun r : Fin N => ((rowS A r : ℤ) : ℚ) ≤ BS / ε ∧ (rowR A r : ℚ) ≤ BR / ε
    ∧ rowPb A b r ≤ BB / ε with hG
  have hGcard : (1 - 3 * ε) * N ≤ (G.card : ℚ) := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun r : Fin N => ((rowS A r : ℤ) : ℚ) ≤ BS / ε ∧ (rowR A r : ℚ) ≤ BR / ε
        ∧ rowPb A b r ≤ BB / ε)
    rw [card_univ, Fintype.card_fin] at hsplit
    have hsub : (univ.filter fun r : Fin N => ¬ (((rowS A r : ℤ) : ℚ) ≤ BS / ε
        ∧ (rowR A r : ℚ) ≤ BR / ε ∧ rowPb A b r ≤ BB / ε))
        ⊆ ((univ.filter fun r => BS / ε < ((rowS A r : ℤ) : ℚ))
          ∪ (univ.filter fun r => BR / ε < (rowR A r : ℚ)))
          ∪ (univ.filter fun r => BB / ε < rowPb A b r) := by
      intro r hr
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_le] at hr
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le ((univ.filter fun r => BS / ε < ((rowS A r : ℤ) : ℚ))
          ∪ (univ.filter fun r => BR / ε < (rowR A r : ℚ)))
          (univ.filter fun r => BB / ε < rowPb A b r)
    have h3 := card_union_le (univ.filter fun r => BS / ε < ((rowS A r : ℤ) : ℚ))
          (univ.filter fun r => BR / ε < (rowR A r : ℚ))
    have hsplit' : (G.card : ℚ) + ((univ.filter fun r : Fin N => ¬ (((rowS A r : ℤ) : ℚ) ≤ BS / ε
        ∧ (rowR A r : ℚ) ≤ BR / ε ∧ rowPb A b r ≤ BB / ε)).card : ℚ) = N := by
      exact_mod_cast hsplit
    have hbad : ((univ.filter fun r : Fin N => ¬ (((rowS A r : ℤ) : ℚ) ≤ BS / ε
        ∧ (rowR A r : ℚ) ≤ BR / ε ∧ rowPb A b r ≤ BB / ε)).card : ℚ)
        ≤ ((univ.filter fun r => BS / ε < ((rowS A r : ℤ) : ℚ)).card : ℚ)
          + ((univ.filter fun r => BR / ε < (rowR A r : ℚ)).card : ℚ)
          + ((univ.filter fun r => BB / ε < rowPb A b r).card : ℚ) := by
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
    linarith
  have hε' : 0 < 1 - 3 * ε := by linarith
  have hGne : G.Nonempty := by
    rw [← card_pos]
    have : (0 : ℚ) < G.card := lt_of_lt_of_le (mul_pos hε' hN) hGcard
    exact_mod_cast this
  -- on the good set: `9 L² ≤ 2 d² h_b(r)³`
  have hgood : ∀ r ∈ G, 9 * L ^ 2 ≤ 2 * d ^ 2 * (rowHb A b r : ℚ) ^ 3 := by
    intro r hr
    obtain ⟨hSr, hRr, hPr⟩ := (mem_filter.mp hr).2
    -- (4.1)
    have hc := K3Coupling.couplingBound q N hq3 hodd A hA r
    have hc' : ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1)
        ≤ 4 * (q : ℚ) * ((rowH A r : ℤ) : ℚ) + 2 * (q : ℚ) * ((rowS A r : ℤ) : ℚ) := by
      rw [rowH_eq]
      exact_mod_cast hc
    have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hH : aQ q - ((rowS A r : ℤ) : ℚ) / 2 ≤ ((rowH A r : ℤ) : ℚ) := by
      unfold aQ
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    -- `H_klein(r) ≤ Y` from (7.1)
    have hk0 : 0 ≤ hSmall A b r :=
      sum_nonneg fun J _ => le_min (by exact_mod_cast triple_nonneg A J r) hb.le
    have hsm : 36 * hSmall A b r ^ 3 ≤ 8 * rowPb A b r ^ 3 * (rowR A r : ℚ) :=
      smallBound q N hq A hA b hb.le r
    have hPe : rowPb A b r * ε ≤ BB := (le_div_iff₀ hε).mp hPr
    have hRe : (rowR A r : ℚ) * ε ≤ BR := (le_div_iff₀ hε).mp hRr
    have hP3 : (rowPb A b r * ε) ^ 3 ≤ BB ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg (hP0 r) hε.le) hPe 3
    have hR0 : (0 : ℚ) ≤ (rowR A r : ℚ) := Nat.cast_nonneg _
    have hε4 : 0 < ε ^ 4 := by positivity
    have hkY3 : hSmall A b r ^ 3 ≤ Y ^ 3 := by
      have h1 : 36 * hSmall A b r ^ 3 * ε ^ 4
          ≤ 8 * (rowPb A b r * ε) ^ 3 * ((rowR A r : ℚ) * ε) := by
        have := mul_le_mul_of_nonneg_right hsm hε4.le
        calc 36 * hSmall A b r ^ 3 * ε ^ 4
            ≤ 8 * rowPb A b r ^ 3 * (rowR A r : ℚ) * ε ^ 4 := this
          _ = 8 * (rowPb A b r * ε) ^ 3 * ((rowR A r : ℚ) * ε) := by ring
      have h2 : 8 * (rowPb A b r * ε) ^ 3 * ((rowR A r : ℚ) * ε) ≤ 8 * BB ^ 3 * BR := by
        have hB3 : 0 ≤ BB ^ 3 := le_trans (pow_nonneg (mul_nonneg (hP0 r) hε.le) 3) hP3
        have := mul_le_mul hP3 hRe (mul_nonneg hR0 hε.le) hB3
        linarith
      have h3 : hSmall A b r ^ 3 * (36 * ε ^ 4) ≤ Y ^ 3 * (36 * ε ^ 4) := by linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hkY : hSmall A b r ≤ Y :=
      (pow_le_pow_iff_left₀ hk0 hY (by norm_num : (3 : ℕ) ≠ 0)).mp hkY3
    -- `H_groß(r) ≥ L` from the decomposition and (4.1)
    have hsplit : ((rowH A r : ℤ) : ℚ) = hSmall A b r + hLarge A b r :=
      splitIdentity N (q + 2) q A b r
    have hSdiv : ((rowS A r : ℤ) : ℚ) / 2 ≤ BS / (2 * ε) := by
      have : BS / (2 * ε) = BS / ε / 2 := by ring
      rw [this]
      linarith
    have hLexp : L = aQ q - BS / (2 * ε) - Y := rfl
    have hgL : L ≤ hLarge A b r := by
      rw [hLexp]
      linarith
    -- (7.2)
    have hlg : 36 * hLarge A b r ^ 2 ≤ 8 * d ^ 2 * (rowHb A b r : ℚ) ^ 3 :=
      largeBound q N hq A hA b hb.le r
    have hL2 : L ^ 2 ≤ hLarge A b r ^ 2 := pow_le_pow_left₀ hL.le hgL 2
    linarith
  -- the minimum of `h_b` on `G`
  obtain ⟨r₀, hr₀, hmin⟩ := G.exists_min_image (fun r => (rowHb A b r : ℚ)) hGne
  have hm0 : (0 : ℚ) ≤ (rowHb A b r₀ : ℚ) := Nat.cast_nonneg _
  have hsumG : (G.card : ℚ) * (rowHb A b r₀ : ℚ) ≤ ∑ r, (rowHb A b r : ℚ) := by
    have h1 := card_nsmul_le_sum G (fun r => (rowHb A b r : ℚ)) (rowHb A b r₀ : ℚ) hmin
    have h2 : ∑ r ∈ G, (rowHb A b r : ℚ) ≤ ∑ r, (rowHb A b r : ℚ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => Nat.cast_nonneg _
    rw [nsmul_eq_mul] at h1
    linarith
  have hmC : (1 - 3 * ε) * (rowHb A b r₀ : ℚ) ≤ CB := by
    have : (N : ℚ) * ((1 - 3 * ε) * (rowHb A b r₀ : ℚ)) ≤ N * CB := by nlinarith
    exact le_of_mul_le_mul_left this hN
  have h9 := hgood r₀ hr₀
  have hcube : ((1 - 3 * ε) * (rowHb A b r₀ : ℚ)) ^ 3 ≤ CB ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hε'.le hm0) hmC 3
  have hpos3 : 0 ≤ (1 - 3 * ε) ^ 3 := pow_nonneg hε'.le 3
  calc 9 * (1 - 3 * ε) ^ 3 * L ^ 2 = (1 - 3 * ε) ^ 3 * (9 * L ^ 2) := by ring
    _ ≤ (1 - 3 * ε) ^ 3 * (2 * d ^ 2 * (rowHb A b r₀ : ℚ) ^ 3) :=
        mul_le_mul_of_nonneg_left h9 hpos3
    _ = 2 * d ^ 2 * ((1 - 3 * ε) * (rowHb A b r₀ : ℚ)) ^ 3 := by ring
    _ ≤ 2 * d ^ 2 * CB ^ 3 := mul_le_mul_of_nonneg_left hcube (by positivity)

end Can464.K3Fin
