/-
Proofs of `WeightedTriangle` ((W)) and `TriangleCount` ((6.1)) of `K3FinChallenge.lean` (Glied 7 of
`docs/fernziel/K3_LEAN_MACHBARKEIT.md`; source `R1_KOPPLUNG_SUPERLINEAR.md` §6.1), commissioned by
`Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_B.md`.

Route (no spectral theorem; as proposed in the feasibility file, §2 Glied 7): over `ℝ`, with
`y_J = √u_J` and the symmetric matrix `M_ij = √w_{ij}` (`i ≠ j`), `M_ii = 0`:
* Hölder `(Σ y²)³ ≤ R (Σ y³)²` from two Cauchy–Schwarz steps (`holder_three`);
* `y_J³ ≤ M_ab M_bc M_ac` for `J = {a, b, c}`, so `6 Σ_J y_J³ ≤ tr(M³)` (`six_sum_le_trace`);
* `tr(M³)² ≤ ‖M‖_F⁶`, i.e. `tr(M³) = Σ_{il} M_li (M²)_il ≤ ‖M‖_F ‖M²‖_F ≤ ‖M‖_F³`, by
  Cauchy–Schwarz twice (`trace_cube_sq_le`);
* `‖M‖_F² = Σ_{i ≠ j} w_{ij} = 2 P_w` (`frobenius_eq`).
Together `36 (Σ u)³ = 36 (Σ y²)³ ≤ 36 R (Σ y³)² ≤ R tr(M³)² ≤ R (2P_w)³ = 8 P_w³ R`.
(6.1) is (W) with `w ∈ {0, 1}`, `u = 1`.
-/
module

public import Mathlib
public import Can464.K3FinChallenge

@[expose] public section

namespace Can464.K3Fin

open Finset

/-! ### Hölder for exponents `3/2` and `3`, polynomial form -/

theorem holder_three {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i ^ 2) ^ 3 ≤ (s.card : ℝ) * (∑ i ∈ s, y i ^ 3) ^ 2 := by
  have h1 : (∑ i ∈ s, y i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, y i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ i ∈ s, y i ^ 2) ^ 2 ≤ (∑ i ∈ s, y i) * ∑ i ∈ s, y i ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (y i))
      (fun i => y i * Real.sqrt (y i))
    have e1 : ∑ i ∈ s, Real.sqrt (y i) * (y i * Real.sqrt (y i)) = ∑ i ∈ s, y i ^ 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [mul_left_comm, Real.mul_self_sqrt (hy i hi), sq]
    have e2 : ∑ i ∈ s, Real.sqrt (y i) ^ 2 = ∑ i ∈ s, y i :=
      sum_congr rfl fun i hi => Real.sq_sqrt (hy i hi)
    have e3 : ∑ i ∈ s, (y i * Real.sqrt (y i)) ^ 2 = ∑ i ∈ s, y i ^ 3 := by
      refine sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hy i hi)]
      ring
    rwa [e1, e2, e3] at hcs
  have hA : 0 ≤ ∑ i ∈ s, y i := sum_nonneg hy
  have hB : 0 ≤ ∑ i ∈ s, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hC : 0 ≤ ∑ i ∈ s, y i ^ 3 := sum_nonneg fun i hi => pow_nonneg (hy i hi) 3
  set A := ∑ i ∈ s, y i
  set B := ∑ i ∈ s, y i ^ 2
  set C := ∑ i ∈ s, y i ^ 3
  rcases eq_or_lt_of_le hB with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ≤ (s.card : ℝ) * C ^ 2 := by positivity
    simpa using this
  · have h4 : B ^ 4 ≤ (s.card : ℝ) * B * C ^ 2 := by
      calc B ^ 4 = (B ^ 2) ^ 2 := by ring
        _ ≤ (A * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = A ^ 2 * C ^ 2 := by ring
        _ ≤ ((s.card : ℝ) * B) * C ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (s.card : ℝ) * B * C ^ 2 := by ring
    have h5 : B * B ^ 3 ≤ B * ((s.card : ℝ) * C ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 hpos

/-! ### The trace bound `tr(M³)² ≤ ‖M‖_F⁶` -/

theorem trace_cube_sq_le {k : ℕ} (M : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, ∑ l, M i j * M j l * M l i) ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) ^ 3 := by
  set F := ∑ i, ∑ j, M i j ^ 2 with hF
  -- `tr(M³) = Σ_{i,l} M_li (M²)_il`
  have htr : ∑ i, ∑ j, ∑ l, M i j * M j l * M l i
      = ∑ p ∈ (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)),
          M p.2 p.1 * ∑ j, M p.1 j * M j p.2 := by
    rw [Finset.sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)))
    (fun p => M p.2 p.1) (fun p => ∑ j, M p.1 j * M j p.2)
  have ha : ∑ p ∈ (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)), M p.2 p.1 ^ 2 = F := by
    rw [Finset.sum_product, hF, Finset.sum_comm]
  have hb : ∑ p ∈ (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)),
      (∑ j, M p.1 j * M j p.2) ^ 2 ≤ F * F := by
    have hpt : ∀ p ∈ (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)),
        (∑ j, M p.1 j * M j p.2) ^ 2 ≤ (∑ j, M p.1 j ^ 2) * ∑ j, M j p.2 ^ 2 :=
      fun p _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    have hc : ∑ l, ∑ j, M j l ^ 2 = F := by rw [hF, Finset.sum_comm]
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, hc, hF]
  rw [htr]
  calc _ ≤ _ := hcs
    _ ≤ F * (F * F) := by
        rw [ha]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = F ^ 3 := by ring

/-! ### Sums over the elements of small sets -/

theorem sum_mem_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (e : Finset α) (g : α → ℝ) :
    ∑ i ∈ e, g i = ∑ i, if i ∈ e then g i else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter]

theorem sum_sets_pairs {k : ℕ} (S : Finset (Finset (Fin k))) (g : Fin k → Fin k → ℝ) :
    ∑ e ∈ S, ∑ i ∈ e, ∑ j ∈ e, g i j
      = ∑ i, ∑ j, ((S.filter fun e => i ∈ e ∧ j ∈ e).card : ℝ) * g i j := by
  calc ∑ e ∈ S, ∑ i ∈ e, ∑ j ∈ e, g i j
      = ∑ e ∈ S, ∑ i, ∑ j, (if i ∈ e ∧ j ∈ e then g i j else 0) := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_mem_eq_sum_ite]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ e
        · simp only [hi, true_and, ite_true]
          rw [sum_mem_eq_sum_ite]
        · simp [hi]
    _ = ∑ i, ∑ j, ∑ e ∈ S, (if i ∈ e ∧ j ∈ e then g i j else 0) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]

theorem sum_sets_triples {k : ℕ} (S : Finset (Finset (Fin k))) (g : Fin k → Fin k → Fin k → ℝ) :
    ∑ e ∈ S, ∑ i ∈ e, ∑ j ∈ e, ∑ l ∈ e, g i j l
      = ∑ i, ∑ j, ∑ l, ((S.filter fun e => i ∈ e ∧ j ∈ e ∧ l ∈ e).card : ℝ) * g i j l := by
  calc ∑ e ∈ S, ∑ i ∈ e, ∑ j ∈ e, ∑ l ∈ e, g i j l
      = ∑ e ∈ S, ∑ i, ∑ j, ∑ l, (if i ∈ e ∧ j ∈ e ∧ l ∈ e then g i j l else 0) := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_mem_eq_sum_ite]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ e
        · simp only [hi, true_and, ite_true]
          rw [sum_mem_eq_sum_ite]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ e
          · simp only [hj, true_and, ite_true]
            rw [sum_mem_eq_sum_ite]
          · simp [hj]
        · simp [hi]
    _ = ∑ i, ∑ j, ∑ l, ∑ e ∈ S, (if i ∈ e ∧ j ∈ e ∧ l ∈ e then g i j l else 0) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]

/-- At most one set of size `m` in a family of `m`-sets contains a given `m`-set `S`. -/
theorem card_filter_superset_le {k m : ℕ} (T : Finset (Finset (Fin k)))
    (hT : T ⊆ (univ : Finset (Fin k)).powersetCard m) (S : Finset (Fin k)) (hS : S.card = m) :
    (T.filter fun e => S ⊆ e).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [mem_filter] at ha hb
  have hca := (mem_powersetCard.mp (hT ha.1)).2
  have hcb := (mem_powersetCard.mp (hT hb.1)).2
  have h1 : S = a := Finset.eq_of_subset_of_card_le ha.2 (by omega)
  have h2 : S = b := Finset.eq_of_subset_of_card_le hb.2 (by omega)
  rw [← h1, ← h2]

/-! ### The matrix `M_ij = √w_{ij}` -/

/-- `M_ij = √w_{{i,j}}` for `i ≠ j`, `M_ii = 0`. -/
noncomputable def sqrtMat {k : ℕ} (w : Finset (Fin k) → ℝ) (i j : Fin k) : ℝ :=
  if i = j then 0 else Real.sqrt (w {i, j})

theorem sqrtMat_self {k : ℕ} (w : Finset (Fin k) → ℝ) (i : Fin k) : sqrtMat w i i = 0 := by
  simp [sqrtMat]

theorem sqrtMat_nonneg {k : ℕ} (w : Finset (Fin k) → ℝ) (i j : Fin k) : 0 ≤ sqrtMat w i j := by
  unfold sqrtMat
  split_ifs
  · exact le_refl 0
  · exact Real.sqrt_nonneg _

theorem pair_mem_powersetCard {k : ℕ} {i j : Fin k} (h : i ≠ j) (J : Finset (Fin k))
    (hi : i ∈ J) (hj : j ∈ J) : ({i, j} : Finset (Fin k)) ∈ J.powersetCard 2 := by
  rw [mem_powersetCard, card_pair h]
  exact ⟨insert_subset hi (singleton_subset_iff.mpr hj), rfl⟩

/-- `‖M‖_F² = Σ_{i ≠ j} w_{ij} = 2 P_w`. -/
theorem frobenius_eq {k : ℕ} (w : Finset (Fin k) → ℝ)
    (hw : ∀ e ∈ (univ : Finset (Fin k)).powersetCard 2, 0 ≤ w e) :
    ∑ i, ∑ j, sqrtMat w i j ^ 2 = 2 * ∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, w e := by
  set g : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else w {i, j} with hg
  have hl : ∀ i j, sqrtMat w i j ^ 2 = g i j := by
    intro i j
    simp only [sqrtMat, hg]
    split_ifs with h
    · simp
    · exact Real.sq_sqrt (hw _ (by
        have := pair_mem_powersetCard h univ (mem_univ i) (mem_univ j)
        simpa using this))
  have hr : ∀ e ∈ (univ : Finset (Fin k)).powersetCard 2, 2 * w e = ∑ i ∈ e, ∑ j ∈ e, g i j := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    rw [sum_pair hab, sum_pair hab, sum_pair hab]
    simp only [hg, ite_true, hab, Ne.symm hab, ite_false, pair_comm b a]
    ring
  rw [mul_sum, sum_congr rfl hr, sum_sets_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hl]
  by_cases hij : i = j
  · simp [hg, hij]
  · have hf : ((univ : Finset (Fin k)).powersetCard 2).filter (fun e => i ∈ e ∧ j ∈ e)
        = {{i, j}} := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hc, hi, hj⟩
        refine (Finset.eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
          (by rw [hc, card_pair hij])).symm
      · rintro rfl
        exact ⟨card_pair hij, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    rw [hf, card_singleton, Nat.cast_one, one_mul]

/-- `6 Σ_{J ∈ 𝒯} y_J³ ≤ tr(M³)` when `0 ≤ y_J ≤ M_ij` for all `i ≠ j` in `J`. -/
theorem six_sum_le_trace {k : ℕ} (w : Finset (Fin k) → ℝ) (T : Finset (Finset (Fin k)))
    (hT : T ⊆ (univ : Finset (Fin k)).powersetCard 3) (y : Finset (Fin k) → ℝ)
    (hy : ∀ J ∈ T, 0 ≤ y J)
    (hyM : ∀ J ∈ T, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → y J ≤ sqrtMat w i j) :
    6 * ∑ J ∈ T, y J ^ 3
      ≤ ∑ i, ∑ j, ∑ l, sqrtMat w i j * sqrtMat w j l * sqrtMat w l i := by
  set M := sqrtMat w
  have hM0 : ∀ i j, 0 ≤ M i j := sqrtMat_nonneg w
  have hMs : ∀ i, M i i = 0 := sqrtMat_self w
  -- per triangle
  have hJ : ∀ J ∈ T, 6 * y J ^ 3 ≤ ∑ i ∈ J, ∑ j ∈ J, ∑ l ∈ J, M i j * M j l * M l i := by
    intro J hJT
    have hc := (mem_powersetCard.mp (hT hJT)).2
    have hprod : ∀ i ∈ J, ∀ j ∈ J, ∀ l ∈ J, i ≠ j → j ≠ l → l ≠ i →
        y J ^ 3 ≤ M i j * M j l * M l i := by
      intro i hi j hj l hl hij hjl hli
      have h1 := hyM J hJT i hi j hj hij
      have h2 := hyM J hJT j hj l hl hjl
      have h3 := hyM J hJT l hl i hi hli
      have h0 := hy J hJT
      calc y J ^ 3 = y J * y J * y J := by ring
        _ ≤ M i j * M j l * M l i := by
          apply mul_le_mul (mul_le_mul h1 h2 h0 (hM0 _ _)) h3 h0
          exact mul_nonneg (hM0 _ _) (hM0 _ _)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
    have ha : a ∈ ({a, b, c} : Finset (Fin k)) := by simp
    have hb : b ∈ ({a, b, c} : Finset (Fin k)) := by simp
    have hc' : c ∈ ({a, b, c} : Finset (Fin k)) := by simp
    have hnot : a ∉ ({b, c} : Finset (Fin k)) := by simp [hab, hac]
    simp only [sum_insert hnot, sum_pair hbc, sqrtMat_self, M, mul_zero, zero_mul, add_zero,
      zero_add]
    have := hprod a ha b hb c hc' hab hbc (Ne.symm hac)
    have := hprod a ha c hc' b hb hac (Ne.symm hbc) (Ne.symm hab)
    have := hprod b hb a ha c hc' (Ne.symm hab) hac (Ne.symm hbc)
    have := hprod b hb c hc' a ha hbc (Ne.symm hac) hab
    have := hprod c hc' a ha b hb (Ne.symm hac) hab hbc
    have := hprod c hc' b hb a ha (Ne.symm hbc) (Ne.symm hab) hac
    linarith
  calc 6 * ∑ J ∈ T, y J ^ 3 = ∑ J ∈ T, 6 * y J ^ 3 := by rw [mul_sum]
    _ ≤ ∑ J ∈ T, ∑ i ∈ J, ∑ j ∈ J, ∑ l ∈ J, M i j * M j l * M l i := sum_le_sum hJ
    _ = ∑ i, ∑ j, ∑ l, ((T.filter fun e => i ∈ e ∧ j ∈ e ∧ l ∈ e).card : ℝ)
          * (M i j * M j l * M l i) := sum_sets_triples T _
    _ ≤ ∑ i, ∑ j, ∑ l, M i j * M j l * M l i := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
        have hG : 0 ≤ M i j * M j l * M l i := by
          have := hM0 i j; have := hM0 j l; have := hM0 l i; positivity
        by_cases hd : i ≠ j ∧ j ≠ l ∧ l ≠ i
        · have hS : ({i, j, l} : Finset (Fin k)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hd.1, Ne.symm hd.2.2]), card_pair hd.2.1]
          have hle := card_filter_superset_le T hT {i, j, l} hS
          have hfe : (T.filter fun e => i ∈ e ∧ j ∈ e ∧ l ∈ e)
              = (T.filter fun e => ({i, j, l} : Finset (Fin k)) ⊆ e) := by
            refine Finset.filter_congr fun e _ => ?_
            simp [insert_subset_iff]
          rw [hfe]
          have : ((T.filter fun e => ({i, j, l} : Finset (Fin k)) ⊆ e).card : ℝ) ≤ 1 := by
            exact_mod_cast hle
          nlinarith
        · have h0 : M i j * M j l * M l i = 0 := by
            simp only [not_and_or, not_not] at hd
            rcases hd with h | h | h
            · rw [h, hMs]; ring
            · rw [h, hMs]; ring
            · rw [h, hMs]; ring
          rw [h0, mul_zero]

/-! ### (W) and (6.1) -/

theorem weightedTriangle_real (k : ℕ) (w : Finset (Fin k) → ℝ) (T : Finset (Finset (Fin k)))
    (u : Finset (Fin k) → ℝ) (hw : ∀ e ∈ (univ : Finset (Fin k)).powersetCard 2, 0 ≤ w e)
    (hT : T ⊆ (univ : Finset (Fin k)).powersetCard 3) (hu : ∀ J ∈ T, 0 ≤ u J)
    (huw : ∀ J ∈ T, ∀ e ∈ J.powersetCard 2, u J ≤ w e) :
    36 * (∑ J ∈ T, u J) ^ 3
      ≤ 8 * (∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, w e) ^ 3 * (T.card : ℝ) := by
  set y : Finset (Fin k) → ℝ := fun J => Real.sqrt (u J) with hydef
  have hy0 : ∀ J ∈ T, 0 ≤ y J := fun J _ => Real.sqrt_nonneg _
  have hsum : ∑ J ∈ T, u J = ∑ J ∈ T, y J ^ 2 :=
    sum_congr rfl fun J hJ => (Real.sq_sqrt (hu J hJ)).symm
  have hyM : ∀ J ∈ T, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → y J ≤ sqrtMat w i j := by
    intro J hJ i hi j hj hij
    simp only [hydef, sqrtMat, hij, ite_false]
    exact Real.sqrt_le_sqrt (huw J hJ _ (pair_mem_powersetCard hij J hi hj))
  have hH := holder_three T y hy0
  have h6 := six_sum_le_trace w T hT y hy0 hyM
  have htr := trace_cube_sq_le (sqrtMat w)
  have hF := frobenius_eq w hw
  set P := ∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, w e
  set tr := ∑ i, ∑ j, ∑ l, sqrtMat w i j * sqrtMat w j l * sqrtMat w l i
  set C := ∑ J ∈ T, y J ^ 3
  have hC : 0 ≤ C := sum_nonneg fun J hJ => pow_nonneg (hy0 J hJ) 3
  have hsq : (6 * C) ^ 2 ≤ tr ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
  rw [hF] at htr
  rw [hsum]
  have hcard : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  calc 36 * (∑ J ∈ T, y J ^ 2) ^ 3 ≤ 36 * ((T.card : ℝ) * C ^ 2) := by linarith
    _ = (T.card : ℝ) * (6 * C) ^ 2 := by ring
    _ ≤ (T.card : ℝ) * (2 * P) ^ 3 := mul_le_mul_of_nonneg_left (hsq.trans htr) hcard
    _ = 8 * P ^ 3 * (T.card : ℝ) := by ring

/-- **(W)** (statement `WeightedTriangle`). -/
theorem weightedTriangle : WeightedTriangle := by
  intro k w T u hw hT hu huw
  have h := weightedTriangle_real k (fun e => (w e : ℝ)) T (fun J => (u J : ℝ))
    (fun e he => by exact_mod_cast hw e he) hT (fun J hJ => by exact_mod_cast hu J hJ)
    (fun J hJ e he => by exact_mod_cast huw J hJ e he)
  exact_mod_cast h

/-- **(6.1)** (statement `TriangleCount`): (W) with `w = 1_E`, `u = 1`. -/
theorem triangleCount : TriangleCount := by
  intro k E hE
  set T := ((univ : Finset (Fin k)).powersetCard 3).filter fun J => J.powersetCard 2 ⊆ E
  have h := weightedTriangle k (fun e => if e ∈ E then 1 else 0) T (fun _ => 1)
    (fun e _ => by split_ifs <;> norm_num) (filter_subset _ _) (fun _ _ => zero_le_one)
    (fun J hJ e he => by
      have : e ∈ E := (mem_filter.mp hJ).2 he
      simp [this])
  have hw : ∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, (if e ∈ E then (1 : ℚ) else 0)
      = (E.card : ℚ) := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  rw [hw, sum_const, nsmul_eq_mul, mul_one] at h
  -- `36 t³ ≤ 8 h³ t`
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]
    positivity
  · have ht : (0 : ℚ) < T.card := by exact_mod_cast hpos
    have h2 : 36 * (T.card : ℚ) ^ 2 ≤ 8 * (E.card : ℚ) ^ 3 := by
      have : (T.card : ℚ) * (36 * (T.card : ℚ) ^ 2) ≤ (T.card : ℚ) * (8 * (E.card : ℚ) ^ 3) := by
        nlinarith
      exact le_of_mul_le_mul_left this ht
    exact_mod_cast h2

end Can464.K3Fin
