/-
Proofs of `RowLargeBound` ((M7)) and `K4FinBound` (K4-fin) of `K4Challenge.lean`, commissioned by
`Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K4.md`. Source:
`R1_EXPONENT_32_CHATGPT.md` §5.2–§5.3. Builds on stage A ((4.1), `couplingBound`), stage B
(`smallBound` (7.1), `splitIdentity`, `budgets`, `k3FinBound`) and `K4Row.lean` ((M7)).

Route (root-free form of §5.2–§5.3): `b = 2q/3`; assume `9d² ≤ q³`, `q ≥ 101`.
* `d > 0` (`d_pos`, from K3-fin at `d = 0`), so all budgets are positive.
* Uniform rational bounds (§5.3): `A ≥ A₀q²`, `B_S ≤ s₀d`, `B_R ≤ r₀d`, `B_b ≤ p₀d`,
  `C_b ≤ t₀d/q`; hence `2B_b³B_R ≤ 9(9/20)⁴A³` (`a_bound`, i.e. `a ≤ 9/20`) and
  `B_S(C_b + 3/2) ≤ 3(53/100)²A` (`g_bound`, i.e. `g ≤ 53/100`).
* Per row (`row_score`): with `p = P_b/B_b`, `ρ = R/B_R`, `s = S/B_S`, `w = (h_b + 3/2)/(C_b + 3/2)`:
  `(H_klein/A)³ ≤ (9/20)⁴ p³ρ` from (7.1), `(H_groß + S/2)/A ≤ (53/100)² s w` from (M7), and
  `H_klein/A + (H_groß + S/2)/A ≥ 1` from (4.1); then (`row_core`, AM–GM and `u + v < 1 ⇒
  u^{4/3} ≤ u, v² ≤ v`) `ū + v̄ ≥ 1` with `ū = (9/20)(3p + ρ)/4`, `v̄ = (53/100)(s + w)/2`.
* Averaging over the rows with the four budgets (`average`): `1 ≤ 9/20 + 53/100`, false.
-/
module

public import Mathlib
public import Can464.K3CouplingChain
public import Can464.K3FinChallenge
public import Can464.K3FinChain
public import Can464.K3LimitChain
public import Can464.K4Challenge
public import Can464.K4Row

@[expose] public section

namespace Can464.K4

open Finset Can464.K3Fin

/-- **(M7)** (statement `RowLargeBound`). -/
theorem rowLargeBound : RowLargeBound := by
  intro q N A hA b hb r
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      exact (A r 0).elim0
    · exact h0
  exact rowLargeBound_row hq hA b hb r

/-! ### `d > 0` -/

theorem aQ_pos (q : ℕ) (hq : 3 ≤ q) : 0 < aQ q := by
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq
  unfold aQ
  apply div_pos
  · nlinarith
  · linarith

/-- `d > 0`: for `d = 0` K3-fin (with `ε = 1/4`, `b = 1`, `Y = 0`) is contradictory. -/
theorem d_pos (q N : ℕ) (hq : 3 ≤ q) (hodd : Odd q) (A : Fin N → Fin (q + 2) → Fin q)
    (hA : K3Fin.IsCoveringArray N 3 (q + 2) q A) : 0 < excessD q N := by
  have hd0 := excessD_nonneg (show 1 ≤ q by omega) hA
  by_contra h
  have hd : excessD q N = 0 := le_antisymm (not_lt.mp h) hd0
  have hB : budgetB q N 1 = 0 := by
    unfold budgetB
    rw [hd]
    ring
  have hR : budgetR q N = 0 := by
    unfold budgetR
    rw [hd]
    ring
  have hS : budgetS q N = 0 := by
    unfold budgetS
    rw [hd]
    ring
  have hL : marginL q N (1 / 4) 0 = aQ q := by
    unfold marginL
    rw [hS]
    ring
  have hA0 := aQ_pos q hq
  have hfin := k3FinBound q N hq hodd A hA (1 / 4) 1 0 (by norm_num) (by norm_num) one_pos le_rfl
    (by rw [hB, hR]; norm_num) (by rw [hL]; exact hA0)
  rw [hL, hd] at hfin
  have : 0 < 9 * (1 - 3 * (1 / 4 : ℚ)) ^ 3 * aQ q ^ 2 := by positivity
  linarith

/-! ### Uniform bounds for `q ≥ 101`, `b = 2q/3` (§5.3) -/

theorem D0_bound (q : ℚ) (hq : 101 ≤ q) : (q + 2) * (q + 1) ≤ 10506 / 10201 * q ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show (0 : ℚ) ≤ 305 * q + 202 by linarith)]

theorem aQ_ge (q : ℕ) (hq : (101 : ℚ) ≤ q) : 255000 / 1030301 * (q : ℚ) ^ 2 ≤ aQ q := by
  unfold aQ
  rw [le_div_iff₀ (by positivity)]
  have h1 : (100 : ℚ) * q ≤ 101 * ((q : ℚ) - 1) := by linarith
  have h2 : (10200 : ℚ) * (q : ℚ) ^ 2 ≤ 10201 * ((q : ℚ) ^ 2 - 1) := by nlinarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  linarith

section Budgets101

variable {q N : ℕ}

theorem budgetS_le101 (hq : (101 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N)
    (h30 : 30 * excessD q N ≤ (q : ℚ) ^ 2) : budgetS q N ≤ 3193 / 3030 * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  unfold budgetS
  rw [div_le_iff₀ hN]
  set d := excessD q N
  have h1 : (q : ℚ) + 2 ≤ 103 / 101 * q := by linarith
  have h2 : (q : ℚ) ^ 2 + d ≤ 31 / 30 * (q : ℚ) ^ 2 := by linarith
  have h3 : ((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d) ≤ 3193 / 3030 * (q : ℚ) ^ 3 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  calc ((q : ℚ) + 2) * d * ((q : ℚ) ^ 2 + d) = d * (((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d)) := by
        ring
    _ ≤ d * (3193 / 3030 * (q : ℚ) ^ 3) := mul_le_mul_of_nonneg_left h3 hd0
    _ ≤ d * (3193 / 3030 * N) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = 3193 / 3030 * d * N := by ring

theorem cube_bound (hq : (101 : ℚ) ≤ q) :
    ((q : ℚ) + 2) * ((q : ℚ) + 1) * q ≤ 10506 / 10201 * (q : ℚ) ^ 3 := by
  have := mul_le_mul_of_nonneg_right (D0_bound q hq) (show (0 : ℚ) ≤ q by positivity)
  linarith

theorem budgetR_le101 (hq : (101 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) :
    budgetR q N ≤ 3502 / 10201 * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  unfold budgetR
  rw [K3Limit.choose_three_eq, div_le_iff₀ hN]
  set d := excessD q N
  have h1 := cube_bound hq
  calc 2 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q / 6) * d
      = d * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q / 3) := by ring
    _ ≤ d * (10506 / 10201 * (q : ℚ) ^ 3 / 3) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (10506 / 10201 * N / 3) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = 3502 / 10201 * d * N := by ring

theorem budgetB_le101 (hq : (101 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) :
    budgetB q N (2 * q / 3) ≤ 8755 / 10201 * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  unfold budgetB
  rw [K3Limit.choose_two_eq, div_le_iff₀ hN]
  set d := excessD q N
  have h1 := cube_bound hq
  calc ((q : ℚ) + 2 * q / 3) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d
      = d * (5 / 6 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q)) := by ring
    _ ≤ d * (5 / 6 * (10506 / 10201 * (q : ℚ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (5 / 6 * (10506 / 10201 * N)) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = 8755 / 10201 * d * N := by ring

theorem budgetC_le101 (hq : (101 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) :
    budgetC q N (2 * q / 3) ≤ 26265 / 20402 * excessD q N / q := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  have hqpos : (0 : ℚ) < q := by linarith
  unfold budgetC
  rw [K3Limit.choose_two_eq]
  have hqb : (q : ℚ) / (2 * q / 3) = 3 / 2 := by
    rw [div_eq_iff (by positivity)]
    ring
  rw [hqb, div_le_div_iff₀ hN hqpos]
  set d := excessD q N
  have h1 := cube_bound hq
  calc (1 + 3 / 2) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d * q
      = d * (5 / 4 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q)) := by ring
    _ ≤ d * (5 / 4 * (10506 / 10201 * (q : ℚ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (5 / 4 * (10506 / 10201 * N)) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = 26265 / 20402 * d * N := by ring

theorem budgets_pos (hq : 1 ≤ q) (hd : 0 < excessD q N) (b : ℚ) (hb : 0 < b) :
    0 < budgetS q N ∧ 0 < budgetR q N ∧ 0 < budgetB q N b ∧ 0 ≤ budgetC q N b := by
  have hNq := K3Limit.N_ge hd.le
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  have hC3 : (0 : ℚ) < (((q + 2).choose 3 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC2 : (0 : ℚ) < (((q + 2).choose 2 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold budgetS
    exact div_pos (mul_pos (mul_pos (by positivity) hd) (by positivity)) hN
  · unfold budgetR
    exact div_pos (mul_pos (mul_pos (by norm_num) hC3) hd) hN
  · unfold budgetB
    exact div_pos (mul_pos (mul_pos (by positivity) hC2) hd) hN
  · unfold budgetC
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hC2.le) hd.le) hN.le

end Budgets101

/-- `a ≤ 9/20` in the form `2 B_b³ B_R ≤ 9 (9/20)⁴ A³`. -/
theorem a_bound (q d A P0 R0 : ℚ) (hq : 0 ≤ q) (hd : 0 ≤ d) (h9 : 9 * d ^ 2 ≤ q ^ 3)
    (hA : 255000 / 1030301 * q ^ 2 ≤ A) (hP0 : 0 ≤ P0) (hP : P0 ≤ 8755 / 10201 * d)
    (hR0 : 0 ≤ R0) (hR : R0 ≤ 3502 / 10201 * d) :
    2 * P0 ^ 3 * R0 ≤ 9 * (9 / 20) ^ 4 * A ^ 3 := by
  have h1 : P0 ^ 3 ≤ (8755 / 10201 * d) ^ 3 := pow_le_pow_left₀ hP0 hP 3
  have h2 : P0 ^ 3 * R0 ≤ (8755 / 10201 * d) ^ 3 * (3502 / 10201 * d) :=
    mul_le_mul h1 hR hR0 (by positivity)
  have h3 : 81 * d ^ 4 ≤ q ^ 6 := by
    have := mul_le_mul h9 h9 (by positivity) (by positivity)
    linarith
  have h4 : (255000 / 1030301 * q ^ 2) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) hA 3
  have hnum : 2 * ((8755 / 10201 : ℚ) ^ 3 * (3502 / 10201)) / 81
      ≤ 9 * (9 / 20) ^ 4 * (255000 / 1030301) ^ 3 := by norm_num
  have hq6 : 0 ≤ q ^ 6 := by positivity
  have h5 := mul_le_mul_of_nonneg_right hnum hq6
  have e1 : (8755 / 10201 * d) ^ 3 * (3502 / 10201 * d)
      = (8755 / 10201) ^ 3 * (3502 / 10201) * d ^ 4 := by ring
  have e2 : (255000 / 1030301 * q ^ 2) ^ 3 = (255000 / 1030301) ^ 3 * q ^ 6 := by ring
  rw [e1] at h2
  rw [e2] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℚ) ≤ 9 * (9 / 20) ^ 4 by norm_num)
  nlinarith

/-- `g ≤ 53/100` in the form `B_S (C_b + 3/2) ≤ 3 (53/100)² A`. -/
theorem g_bound (q d A S0 h0 : ℚ) (hq : 0 < q) (hd : 0 ≤ d) (h9 : 9 * d ^ 2 ≤ q ^ 3)
    (h30 : 30 * d ≤ q ^ 2) (hA : 255000 / 1030301 * q ^ 2 ≤ A)
    (hS : S0 ≤ 3193 / 3030 * d) (hh0 : 0 ≤ h0) (hh : h0 ≤ 26265 / 20402 * d / q) :
    S0 * (h0 + 3 / 2) ≤ 3 * (53 / 100) ^ 2 * A := by
  have h1 : S0 * (h0 + 3 / 2) ≤ 3193 / 3030 * d * (26265 / 20402 * d / q + 3 / 2) :=
    mul_le_mul hS (by linarith) (by positivity) (by positivity)
  have h2 : d * (d / q) ≤ q ^ 2 / 9 := by
    rw [mul_div_assoc', div_le_div_iff₀ hq (by norm_num)]
    nlinarith
  have e : 3193 / 3030 * d * (26265 / 20402 * d / q + 3 / 2)
      = 3193 / 3030 * (26265 / 20402) * (d * (d / q)) + 3193 / 3030 * (3 / 2) * d := by ring
  have hnum : 3193 / 3030 * ((26265 / 20402 : ℚ) / 9 + 1 / 20)
      ≤ 3 * (53 / 100) ^ 2 * (255000 / 1030301) := by norm_num
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hnum hq2
  have h4 := mul_le_mul_of_nonneg_left hA (show (0 : ℚ) ≤ 3 * (53 / 100) ^ 2 by norm_num)
  linarith

/-! ### One row (§5.2) -/

/-- The root-free core of §5.2: `x³ ≤ α⁴ p³ρ`, `y ≤ γ² s w`, `x + y ≥ 1` imply
`α(3p + ρ)/4 + γ(s + w)/2 ≥ 1`. -/
theorem row_core (x y p ρ s w α γ : ℚ) (hx0 : 0 ≤ x) (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hx : x ^ 3 ≤ α ^ 4 * (p ^ 3 * ρ))
    (hy : y ≤ γ ^ 2 * (s * w)) (hxy : 1 ≤ x + y) :
    1 ≤ α * (3 * p + ρ) / 4 + γ * (s + w) / 2 := by
  set m := (3 * p + ρ) / 4 with hm
  have hm0 : 0 ≤ m := by positivity
  -- AM–GM for `p, p, p, ρ` and for `s, w`
  have amgm1 : p ^ 3 * ρ ≤ m ^ 4 := by
    have e : m ^ 4 - p ^ 3 * ρ = (m - p) ^ 2 * (m ^ 2 + 2 * m * p + 3 * p ^ 2) := by
      rw [hm]
      ring
    have : 0 ≤ (m - p) ^ 2 * (m ^ 2 + 2 * m * p + 3 * p ^ 2) := by positivity
    linarith
  have amgm2 : s * w ≤ ((s + w) / 2) ^ 2 := by nlinarith [sq_nonneg (s - w)]
  set u := α * m with hu
  set v := γ * ((s + w) / 2) with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hxu : x ^ 3 ≤ u ^ 4 := by
    have := mul_le_mul_of_nonneg_left amgm1 (show 0 ≤ α ^ 4 by positivity)
    have e : u ^ 4 = α ^ 4 * m ^ 4 := by rw [hu]; ring
    linarith
  have hyv : y ≤ v ^ 2 := by
    have := mul_le_mul_of_nonneg_left amgm2 (show 0 ≤ γ ^ 2 by positivity)
    have e : v ^ 2 = γ ^ 2 * ((s + w) / 2) ^ 2 := by rw [hv]; ring
    linarith
  have goal_eq : α * (3 * p + ρ) / 4 + γ * (s + w) / 2 = u + v := by
    rw [hu, hv, hm]
    ring
  rw [goal_eq]
  by_contra hlt
  push Not at hlt
  have hu1 : u ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hxu' : x ≤ u := by
    have h43 : u ^ 4 ≤ u ^ 3 := by
      have := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ u ^ 3 by positivity)
      have e : u ^ 4 = u ^ 3 * u := by ring
      linarith
    exact (pow_le_pow_iff_left₀ hx0 hu0 (by norm_num : (3 : ℕ) ≠ 0)).mp (hxu.trans h43)
  have hyv' : y ≤ v := by
    have : v ^ 2 ≤ v := by nlinarith
    linarith
  linarith

/-- The coupling (4.1) for a row, in the form `A_q ≤ H_klein + H_groß + S/2`. -/
theorem coupling_row {q N : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) {A : Fin N → Fin (q + 2) → Fin q}
    (hA : K3Fin.IsCoveringArray N 3 (q + 2) q A) (b : ℚ) (r : Fin N) :
    aQ q ≤ hSmall A b r + hLarge A b r + ((rowS A r : ℤ) : ℚ) / 2 := by
  have hc := K3Coupling.couplingBound q N hq3 hodd A hA r
  have hc' : ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1)
      ≤ 4 * (q : ℚ) * ((rowH A r : ℤ) : ℚ) + 2 * (q : ℚ) * ((rowS A r : ℤ) : ℚ) := by
    rw [rowH_eq]
    exact_mod_cast hc
  have hsplit : ((rowH A r : ℤ) : ℚ) = hSmall A b r + hLarge A b r := splitIdentity N (q + 2) q A b r
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold aQ
  rw [div_le_iff₀ (by positivity)]
  rw [hsplit] at hc'
  linarith

/-- §5.2 for one row: the affine separation inequality. -/
theorem row_score {q N : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) {A : Fin N → Fin (q + 2) → Fin q}
    (hA : K3Fin.IsCoveringArray N 3 (q + 2) q A) (b : ℚ) (hb : 0 ≤ b) (α γ : ℚ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hP0 : 0 < budgetB q N b) (hR0 : 0 < budgetR q N) (hS0 : 0 < budgetS q N)
    (hh0 : 0 ≤ budgetC q N b) (ha : 2 * budgetB q N b ^ 3 * budgetR q N ≤ 9 * α ^ 4 * aQ q ^ 3)
    (hg : budgetS q N * (budgetC q N b + 3 / 2) ≤ 3 * γ ^ 2 * aQ q) (r : Fin N) :
    1 ≤ α * (3 * (rowPb A b r / budgetB q N b) + (rowR A r : ℚ) / budgetR q N) / 4
      + γ * (((rowS A r : ℤ) : ℚ) / budgetS q N
        + ((rowHb A b r : ℚ) + 3 / 2) / (budgetC q N b + 3 / 2)) / 2 := by
  have hq1 : 1 ≤ q := by omega
  have hk : 3 ≤ q + 2 := by omega
  have hAq := aQ_pos q hq3
  set Aq := aQ q
  set P0 := budgetB q N b
  set R0 := budgetR q N
  set S0 := budgetS q N
  set h0 := budgetC q N b
  set Hk := hSmall A b r
  set Hg := hLarge A b r
  set S := ((rowS A r : ℤ) : ℚ)
  set P := rowPb A b r
  set R := (rowR A r : ℚ)
  set h := (rowHb A b r : ℚ)
  have hHk0 : 0 ≤ Hk := sum_nonneg fun J _ => le_min (by exact_mod_cast triple_nonneg A J r) hb
  have hHg0 : 0 ≤ Hg := sum_nonneg fun J _ => le_max_right _ _
  have hS0' : 0 ≤ S := by
    have : S = ∑ i, ((colExcess A i (A r i) : ℤ) : ℚ) := by
      simp only [S]
      unfold rowS
      push_cast
      rfl
    rw [this]
    exact sum_nonneg fun i _ => col_nonneg hA hq1 i r
  have hP0' : 0 ≤ P := sum_nonneg fun e he => le_min (by exact_mod_cast pair_nonneg hA hk he r) hb
  have hR0' : 0 ≤ R := Nat.cast_nonneg _
  have hh0' : 0 ≤ h := Nat.cast_nonneg _
  have hsmall : 36 * Hk ^ 3 ≤ 8 * P ^ 3 * R := smallBound q N hq1 A hA b hb r
  have hM7 : 3 * Hg ≤ S * h := rowLargeBound_row hq1 hA b hb r
  have hcpl : Aq ≤ Hk + Hg + S / 2 := coupling_row hq3 hodd hA b r
  have hc0 : 0 < h0 + 3 / 2 := by linarith
  -- the normalised quantities
  set p := P / P0 with hp
  set ρ := R / R0 with hρ
  set s := S / S0 with hs
  set w := (h + 3 / 2) / (h0 + 3 / 2) with hw
  have hp0 : 0 ≤ p := div_nonneg hP0' hP0.le
  have hρ0 : 0 ≤ ρ := div_nonneg hR0' hR0.le
  have hs0 : 0 ≤ s := div_nonneg hS0' hS0.le
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hc0.le
  -- `x³ ≤ α⁴ p³ ρ`
  have hx : (Hk / Aq) ^ 3 ≤ α ^ 4 * (p ^ 3 * ρ) := by
    set t := p ^ 3 * ρ with ht
    have ht0 : 0 ≤ t := by positivity
    have e : P ^ 3 * R = P0 ^ 3 * R0 * t := by
      rw [ht, hp, hρ]
      field_simp
    have h1 := mul_le_mul_of_nonneg_right ha ht0
    have hs2 : 36 * Hk ^ 3 ≤ 8 * (P0 ^ 3 * R0 * t) := by
      rw [← e]
      linarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  -- `y ≤ γ² s w`
  have hy : (Hg + S / 2) / Aq ≤ γ ^ 2 * (s * w) := by
    have e : S * (h + 3 / 2) = S0 * (h0 + 3 / 2) * (s * w) := by
      rw [hs, hw]
      field_simp
    have h1 := mul_le_mul_of_nonneg_right hg (mul_nonneg hs0 hw0)
    rw [div_le_iff₀ hAq]
    have h2 : Hg + S / 2 ≤ S * (h + 3 / 2) / 3 := by linarith
    rw [e] at h2
    nlinarith
  have hxy : 1 ≤ Hk / Aq + (Hg + S / 2) / Aq := by
    rw [← add_div, le_div_iff₀ hAq]
    linarith
  exact row_core (Hk / Aq) ((Hg + S / 2) / Aq) p ρ s w α γ (div_nonneg hHk0 hAq.le)
    hp0 hρ0 hs0 hw0 hα hγ hx hy hxy

/-! ### Averaging -/

/-- If every row satisfies the separation inequality and the four row sums obey the budgets,
then `1 ≤ α + γ`. -/
theorem average (N : ℕ) (hN : (0 : ℚ) < N) (P R S h : Fin N → ℚ) (P0 R0 S0 h0 α γ : ℚ)
    (hP0 : 0 < P0) (hR0 : 0 < R0) (hS0 : 0 < S0) (hh0 : 0 ≤ h0) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsP : ∑ r, P r ≤ N * P0) (hsR : ∑ r, R r ≤ N * R0) (hsS : ∑ r, S r ≤ N * S0)
    (hsh : ∑ r, h r ≤ N * h0)
    (hrow : ∀ r, 1 ≤ α * (3 * (P r / P0) + R r / R0) / 4
      + γ * (S r / S0 + (h r + 3 / 2) / (h0 + 3 / 2)) / 2) :
    1 ≤ α + γ := by
  have hc0 : 0 < h0 + 3 / 2 := by linarith
  set c1 := 3 * α / (4 * P0) with hc1d
  set c2 := α / (4 * R0) with hc2d
  set c3 := γ / (2 * S0) with hc3d
  set c4 := γ / (2 * (h0 + 3 / 2)) with hc4d
  set c5 := 3 * γ / (4 * (h0 + 3 / 2)) with hc5d
  have hrow' : ∀ r, 1 ≤ c1 * P r + c2 * R r + c3 * S r + c4 * h r + c5 := by
    intro r
    have := hrow r
    have e : α * (3 * (P r / P0) + R r / R0) / 4 + γ * (S r / S0 + (h r + 3 / 2) / (h0 + 3 / 2)) / 2
        = c1 * P r + c2 * R r + c3 * S r + c4 * h r + c5 := by
      rw [hc1d, hc2d, hc3d, hc4d, hc5d]
      field_simp
      ring
    linarith
  have hsum : ∑ _r : Fin N, (1 : ℚ) ≤ ∑ r, (c1 * P r + c2 * R r + c3 * S r + c4 * h r + c5) :=
    sum_le_sum fun r _ => hrow' r
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have hc4 : 0 ≤ c4 := by positivity
  have b1 := mul_le_mul_of_nonneg_left hsP hc1
  have b2 := mul_le_mul_of_nonneg_left hsR hc2
  have b3 := mul_le_mul_of_nonneg_left hsS hc3
  have b4 := mul_le_mul_of_nonneg_left hsh hc4
  have e1 : c1 * (N * P0) = 3 * α / 4 * N := by rw [hc1d]; field_simp
  have e2 : c2 * (N * R0) = α / 4 * N := by rw [hc2d]; field_simp
  have e3 : c3 * (N * S0) = γ / 2 * N := by rw [hc3d]; field_simp
  have e4 : c4 * (N * h0) + N * c5 = γ / 2 * N := by rw [hc4d, hc5d]; field_simp; ring
  have hfin : (N : ℚ) * 1 ≤ N * (α + γ) := by linarith
  exact le_of_mul_le_mul_left hfin hN

/-! ### K4-fin -/

/-- `30 d ≤ q²` from `9d² ≤ q³`, `q ≥ 100`. -/
theorem d_le_q2 (q d : ℚ) (hq : 100 ≤ q) (hd : 0 ≤ d) (h9 : 9 * d ^ 2 ≤ q ^ 3) : 30 * d ≤ q ^ 2 := by
  have h1 : (30 * d) ^ 2 ≤ (q ^ 2) ^ 2 := by
    have : 100 * q ^ 3 ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right hq (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h1

/-- **K4-fin** (statement `K4FinBound`). -/
theorem k4FinBound : K4FinBound := by
  intro q N hq hodd A hA
  have hq3 : 3 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq' : (101 : ℚ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < q := by linarith
  by_contra hcon
  push Not at hcon
  have hd := d_pos q N hq3 hodd A hA
  have hdN : excessD q N = (N : ℚ) - (q : ℚ) ^ 3 := rfl
  rw [← hdN] at hcon
  set d := excessD q N with hddef
  have h30 := d_le_q2 q d (by linarith) hd.le hcon
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) (K3Limit.N_ge hd.le)
  set b : ℚ := 2 * q / 3 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨hS0, hR0, hP0, hh0⟩ := budgets_pos hq1 hd b hb0
  have ha := a_bound q d (aQ q) (budgetB q N b) (budgetR q N) hqpos.le hd.le hcon (aQ_ge q hq')
    hP0.le (budgetB_le101 hq' hd.le) hR0.le (budgetR_le101 hq' hd.le)
  have hg := g_bound q d (aQ q) (budgetS q N) (budgetC q N b) hqpos hd.le hcon h30 (aQ_ge q hq')
    (budgetS_le101 hq' hd.le h30) hh0 (budgetC_le101 hq' hd.le)
  obtain ⟨hsS, hsR, hsP, hsh⟩ := budgets q N hq1 A hA b hb0
  have hrow := row_score hq3 hodd hA b hb0.le (9 / 20) (53 / 100) (by norm_num) (by norm_num)
    hP0 hR0 hS0 hh0 ha hg
  have := average N hN (fun r => rowPb A b r) (fun r => (rowR A r : ℚ))
    (fun r => ((rowS A r : ℤ) : ℚ)) (fun r => (rowHb A b r : ℚ)) (budgetB q N b) (budgetR q N)
    (budgetS q N) (budgetC q N b) (9 / 20) (53 / 100) hP0 hR0 hS0 hh0 (by norm_num) (by norm_num)
    hsP hsR hsS hsh hrow
  norm_num at this

end Can464.K4
