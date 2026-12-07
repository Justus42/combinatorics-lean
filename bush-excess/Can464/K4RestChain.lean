/-
Proof of `K4FinBound81` of `K4RestChallenge.lean` (K4-fin from `q ≥ 81`), commissioned by
`Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K4_REST.md`. Source:
`R1_ELEGANZ_CHATGPT.md` §3(b), on top of the chain of `K4Chain.lean` (`R1_EXPONENT_32_CHATGPT.md`
§5.2–§5.3).

The chain of `K4Chain.lean` is parametrised here instead of copied (`k4_param`): the per-row
inequality `row_score`, the averaging `average`, `d_pos` and `budgets_pos` are reused unchanged; only
the uniform bounds of §5.3, which were written for `q ≥ 101`, are restated with free constants:

* `q + 2 ≤ c₁ q`, `(q + 2)(q + 1) ≤ D q²`, `A₀ q² ≤ A_q` (facts about `q`),
* `d² ≤ κ q³` (the assumption to be refuted) and `θ² κ ≤ q`, hence `θ d ≤ q²`,
* then `B_S ≤ c₁ (1 + 1/θ) d`, `B_R ≤ (D/3) d`, `B_b ≤ (5D/6) d`, `C_b ≤ (5D/4) d/q` for `b = 2q/3`,
* and two rational conditions on the constants alone:
  `(Ca)  2 (5D/6)³ (D/3) κ² ≤ 9 α⁴ A₀³` (that is `a ≤ α`) and
  `(Cg)  c₁ (1 + 1/θ) ((5D/4) κ + 3/(2θ)) ≤ 3 γ² A₀` (that is `g ≤ γ`).
With `α + γ < 1` the averaging gives a contradiction, so `κ q³ < d²`.

K4-fin from 81 is the instance `κ = 1/9`, `θ = 27`, `c₁ = 83/81`, `D = (83·82)/81²`,
`A₀ = (1 − 1/81)(1 − 1/81²)/4`, `α = 9/20`, `γ = 54/100` (§3(b): `d/q² ≤ 1/27`,
`a⁴ ≤ 1945791161/47775744000 < (9/20)⁴`, `g² ≤ 1712207/5977800 < (54/100)²`, `α + γ = 99/100`).
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K3FinChain
public import Can464.K3LimitChain
public import Can464.K4Chain
public import Can464.K4RestChallenge

@[expose] public section

namespace Can464.K4Rest

open Finset Can464.K3Fin

/-! ### Uniform bounds with free constants (§5.3, parametrised) -/

section Param

variable {q N : ℕ}

/-- `θ d ≤ q²` from `d² ≤ κ q³` and `θ² κ ≤ q`. -/
theorem theta_d_le (q d θ κ : ℚ) (hq : 0 ≤ q) (hd : 0 ≤ d) (hθ : 0 < θ)
    (hdk : d ^ 2 ≤ κ * q ^ 3) (hθκ : θ ^ 2 * κ ≤ q) : θ * d ≤ q ^ 2 := by
  have h1 : (θ * d) ^ 2 ≤ (q ^ 2) ^ 2 := by
    have e1 : (θ * d) ^ 2 = θ ^ 2 * d ^ 2 := by ring
    have h2 : θ ^ 2 * d ^ 2 ≤ θ ^ 2 * (κ * q ^ 3) := mul_le_mul_of_nonneg_left hdk (by positivity)
    have h3 : θ ^ 2 * (κ * q ^ 3) = (θ ^ 2 * κ) * q ^ 3 := by ring
    have h4 : (θ ^ 2 * κ) * q ^ 3 ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right hθκ (by positivity)
    have e2 : (q ^ 2) ^ 2 = q * q ^ 3 := by ring
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h1

theorem budgetS_le_param (c1 θ : ℚ) (hq : (1 : ℚ) ≤ q) (hθ : 0 < θ)
    (hc1 : (q : ℚ) + 2 ≤ c1 * q) (hd0 : 0 ≤ excessD q N) (hθd : θ * excessD q N ≤ (q : ℚ) ^ 2) :
    budgetS q N ≤ c1 * (1 + 1 / θ) * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  unfold budgetS
  rw [div_le_iff₀ hN]
  set d := excessD q N
  have hc1q : 0 ≤ c1 * q := by linarith
  have hc1p : 0 ≤ c1 := by
    by_contra h
    push Not at h
    have : c1 * q < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  have h2 : (q : ℚ) ^ 2 + d ≤ (1 + 1 / θ) * (q : ℚ) ^ 2 := by
    have : d ≤ (q : ℚ) ^ 2 / θ := by
      rw [le_div_iff₀ hθ]
      linarith
    have e : (1 + 1 / θ) * (q : ℚ) ^ 2 = (q : ℚ) ^ 2 + (q : ℚ) ^ 2 / θ := by ring
    linarith
  have h3 : ((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d) ≤ c1 * (1 + 1 / θ) * (q : ℚ) ^ 3 := by
    have := mul_le_mul hc1 h2 (by positivity) hc1q
    have e : c1 * q * ((1 + 1 / θ) * (q : ℚ) ^ 2) = c1 * (1 + 1 / θ) * (q : ℚ) ^ 3 := by ring
    linarith
  have hk0 : 0 ≤ c1 * (1 + 1 / θ) := by positivity
  calc ((q : ℚ) + 2) * d * ((q : ℚ) ^ 2 + d) = d * (((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d)) := by
        ring
    _ ≤ d * (c1 * (1 + 1 / θ) * (q : ℚ) ^ 3) := mul_le_mul_of_nonneg_left h3 hd0
    _ ≤ d * (c1 * (1 + 1 / θ) * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNq hk0) hd0
    _ = c1 * (1 + 1 / θ) * d * N := by ring

theorem cube_bound_param (D : ℚ) (hq : (0 : ℚ) ≤ q)
    (hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ D * (q : ℚ) ^ 2) :
    ((q : ℚ) + 2) * ((q : ℚ) + 1) * q ≤ D * (q : ℚ) ^ 3 := by
  have := mul_le_mul_of_nonneg_right hD hq
  have e : D * (q : ℚ) ^ 2 * q = D * (q : ℚ) ^ 3 := by ring
  linarith

theorem budgetR_le_param (D : ℚ) (hD0 : 0 ≤ D)
    (hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ D * (q : ℚ) ^ 2) (hd0 : 0 ≤ excessD q N) :
    budgetR q N ≤ D / 3 * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have h1 := cube_bound_param D hq0 hD
  unfold budgetR
  rw [K3Limit.choose_three_eq]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp
    positivity
  have hN : (0 : ℚ) < N := by exact_mod_cast hNpos
  rw [div_le_iff₀ hN]
  set d := excessD q N
  calc 2 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q / 6) * d
      = d * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q / 3) := by ring
    _ ≤ d * (D * (q : ℚ) ^ 3 / 3) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (D * N / 3) :=
        mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hNq hD0; linarith) hd0
    _ = D / 3 * d * N := by ring

theorem budgetB_le_param (D : ℚ) (hD0 : 0 ≤ D)
    (hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ D * (q : ℚ) ^ 2) (hd0 : 0 ≤ excessD q N) :
    budgetB q N (2 * q / 3) ≤ 5 * D / 6 * excessD q N := by
  have hNq := K3Limit.N_ge hd0
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have h1 := cube_bound_param D hq0 hD
  unfold budgetB
  rw [K3Limit.choose_two_eq]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp
    positivity
  have hN : (0 : ℚ) < N := by exact_mod_cast hNpos
  rw [div_le_iff₀ hN]
  set d := excessD q N
  calc ((q : ℚ) + 2 * q / 3) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d
      = d * (5 / 6 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q)) := by ring
    _ ≤ d * (5 / 6 * (D * (q : ℚ) ^ 3)) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (5 / 6 * (D * N)) :=
        mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hNq hD0; linarith) hd0
    _ = 5 * D / 6 * d * N := by ring

theorem budgetC_le_param (D : ℚ) (hD0 : 0 ≤ D) (hq : (0 : ℚ) < q)
    (hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ D * (q : ℚ) ^ 2) (hd0 : 0 ≤ excessD q N) :
    budgetC q N (2 * q / 3) ≤ 5 * D / 4 * excessD q N / q := by
  have hNq := K3Limit.N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  have h1 := cube_bound_param D hq.le hD
  unfold budgetC
  rw [K3Limit.choose_two_eq]
  have hqb : (q : ℚ) / (2 * q / 3) = 3 / 2 := by
    rw [div_eq_iff (by positivity)]
    ring
  rw [hqb, div_le_div_iff₀ hN hq]
  set d := excessD q N
  calc (1 + 3 / 2) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d * q
      = d * (5 / 4 * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q)) := by ring
    _ ≤ d * (5 / 4 * (D * (q : ℚ) ^ 3)) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ ≤ d * (5 / 4 * (D * N)) :=
        mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hNq hD0; linarith) hd0
    _ = 5 * D / 4 * d * N := by ring

end Param

/-- `a ≤ α` in the form `2 B_b³ B_R ≤ 9 α⁴ A³`, with free constants. -/
theorem a_bound_param (q d A P0 R0 p r κ A₀ α : ℚ) (hq : 0 ≤ q) (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hdk : d ^ 2 ≤ κ * q ^ 3) (hA₀ : 0 ≤ A₀) (hA : A₀ * q ^ 2 ≤ A) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hP0 : 0 ≤ P0) (hP : P0 ≤ p * d) (hR0 : 0 ≤ R0) (hR : R0 ≤ r * d)
    (Ca : 2 * p ^ 3 * r * κ ^ 2 ≤ 9 * α ^ 4 * A₀ ^ 3) :
    2 * P0 ^ 3 * R0 ≤ 9 * α ^ 4 * A ^ 3 := by
  have h1 : P0 ^ 3 ≤ (p * d) ^ 3 := pow_le_pow_left₀ hP0 hP 3
  have h2 : P0 ^ 3 * R0 ≤ (p * d) ^ 3 * (r * d) := mul_le_mul h1 hR hR0 (by positivity)
  have h3 : d ^ 4 ≤ κ ^ 2 * q ^ 6 := by
    have := mul_le_mul hdk hdk (by positivity) (by positivity)
    have e1 : d ^ 4 = d ^ 2 * d ^ 2 := by ring
    have e2 : κ ^ 2 * q ^ 6 = κ * q ^ 3 * (κ * q ^ 3) := by ring
    linarith
  have h4 : (A₀ * q ^ 2) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) hA 3
  have e1 : (p * d) ^ 3 * (r * d) = p ^ 3 * r * d ^ 4 := by ring
  have h5 : p ^ 3 * r * d ^ 4 ≤ p ^ 3 * r * (κ ^ 2 * q ^ 6) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : 2 * p ^ 3 * r * κ ^ 2 * q ^ 6 ≤ 9 * α ^ 4 * A₀ ^ 3 * q ^ 6 :=
    mul_le_mul_of_nonneg_right Ca (by positivity)
  have e2 : (A₀ * q ^ 2) ^ 3 = A₀ ^ 3 * q ^ 6 := by ring
  have h7 : 9 * α ^ 4 * (A₀ ^ 3 * q ^ 6) ≤ 9 * α ^ 4 * A ^ 3 :=
    mul_le_mul_of_nonneg_left (by rw [← e2]; exact h4) (by positivity)
  nlinarith

/-- `g ≤ γ` in the form `B_S (C_b + 3/2) ≤ 3 γ² A`, with free constants. -/
theorem g_bound_param (q d A S0 h0 s t κ θ A₀ γ : ℚ) (hq : 0 < q) (hd : 0 ≤ d) (hθ : 0 < θ)
    (hdk : d ^ 2 ≤ κ * q ^ 3) (hθd : θ * d ≤ q ^ 2) (hA : A₀ * q ^ 2 ≤ A) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hS : S0 ≤ s * d) (hh0 : 0 ≤ h0) (hh : h0 ≤ t * d / q)
    (Cg : s * (t * κ + 3 / (2 * θ)) ≤ 3 * γ ^ 2 * A₀) :
    S0 * (h0 + 3 / 2) ≤ 3 * γ ^ 2 * A := by
  have h1 : S0 * (h0 + 3 / 2) ≤ s * d * (t * d / q + 3 / 2) :=
    mul_le_mul hS (by linarith) (by positivity) (by positivity)
  have h2 : d ^ 2 / q ≤ κ * q ^ 2 := by
    rw [div_le_iff₀ hq]
    have e : κ * q ^ 2 * q = κ * q ^ 3 := by ring
    linarith
  have h3 : d ≤ q ^ 2 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have e : s * d * (t * d / q + 3 / 2) = s * t * (d ^ 2 / q) + 3 / 2 * s * d := by ring
  have h4 : s * t * (d ^ 2 / q) ≤ s * t * (κ * q ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : 3 / 2 * s * d ≤ 3 / 2 * s * (q ^ 2 / θ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e2 : s * t * (κ * q ^ 2) + 3 / 2 * s * (q ^ 2 / θ) = s * (t * κ + 3 / (2 * θ)) * q ^ 2 := by
    field_simp
  have h6 : s * (t * κ + 3 / (2 * θ)) * q ^ 2 ≤ 3 * γ ^ 2 * A₀ * q ^ 2 :=
    mul_le_mul_of_nonneg_right Cg (by positivity)
  have h7 : 3 * γ ^ 2 * A₀ * q ^ 2 ≤ 3 * γ ^ 2 * A := by
    have := mul_le_mul_of_nonneg_left hA (show (0 : ℚ) ≤ 3 * γ ^ 2 by positivity)
    linarith
  linarith

/-! ### The parametrised chain -/

/-- **The chain of `K4Chain.lean`, parametrised.** For odd `q ≥ 3`, every `CA(N; 3, q + 2, q)`
and free constants satisfying the facts about `q` and the two rational conditions `Ca`, `Cg`
(`a ≤ α`, `g ≤ γ`) with `α + γ < 1`: `κ q³ < (N − q³)²`. -/
theorem k4_param {q N : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) {A : Fin N → Fin (q + 2) → Fin q}
    (hA : K3Fin.IsCoveringArray N 3 (q + 2) q A) (c1 D A₀ θ κ α γ : ℚ)
    (hc1 : (q : ℚ) + 2 ≤ c1 * q) (hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ D * (q : ℚ) ^ 2)
    (hA₀ : 0 ≤ A₀) (hAq : A₀ * (q : ℚ) ^ 2 ≤ aQ q) (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (hθκ : θ ^ 2 * κ ≤ q) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hαγ : α + γ < 1)
    (Ca : 2 * (5 * D / 6) ^ 3 * (D / 3) * κ ^ 2 ≤ 9 * α ^ 4 * A₀ ^ 3)
    (Cg : c1 * (1 + 1 / θ) * (5 * D / 4 * κ + 3 / (2 * θ)) ≤ 3 * γ ^ 2 * A₀) :
    κ * (q : ℚ) ^ 3 < ((N : ℚ) - (q : ℚ) ^ 3) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℚ) < q := by linarith
  by_contra hcon
  push Not at hcon
  have hd := K4.d_pos q N hq3 hodd A hA
  have hdN : excessD q N = (N : ℚ) - (q : ℚ) ^ 3 := rfl
  rw [← hdN] at hcon
  set d := excessD q N with hddef
  have hθd := theta_d_le q d θ κ hqpos.le hd.le hθ hcon hθκ
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) (K3Limit.N_ge hd.le)
  have hD0 : 0 ≤ D := by
    have h1 : (0 : ℚ) < D * (q : ℚ) ^ 2 := lt_of_lt_of_le (by positivity) hD
    by_contra h
    push Not at h
    have : D * (q : ℚ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
    linarith
  have hc10 : 0 ≤ c1 := by
    by_contra h
    push Not at h
    have : c1 * q < 0 := mul_neg_of_neg_of_pos h hqpos
    linarith
  set b : ℚ := 2 * q / 3 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨hS0, hR0, hP0, hh0⟩ := K4.budgets_pos hq1 hd b hb0
  have ha := a_bound_param q d (aQ q) (budgetB q N b) (budgetR q N) (5 * D / 6) (D / 3) κ A₀ α
    hqpos.le hd.le hκ hcon hA₀ hAq (by positivity) (by positivity) hP0.le
    (budgetB_le_param D hD0 hD hd.le) hR0.le (budgetR_le_param D hD0 hD hd.le) Ca
  have hg := g_bound_param q d (aQ q) (budgetS q N) (budgetC q N b) (c1 * (1 + 1 / θ)) (5 * D / 4)
    κ θ A₀ γ hqpos hd.le hθ hcon hθd hAq (by positivity) (by positivity)
    (budgetS_le_param c1 θ (by linarith) hθ hc1 hd.le hθd) hh0
    (by have := budgetC_le_param D hD0 hqpos hD hd.le (N := N); rw [hb]; linarith)
    Cg
  obtain ⟨hsS, hsR, hsP, hsh⟩ := budgets q N hq1 A hA b hb0
  have hrow := K4.row_score hq3 hodd hA b hb0.le α γ hα hγ hP0 hR0 hS0 hh0 ha hg
  have := K4.average N hN (fun r => rowPb A b r) (fun r => (rowR A r : ℚ))
    (fun r => ((rowS A r : ℤ) : ℚ)) (fun r => (rowHb A b r : ℚ)) (budgetB q N b) (budgetR q N)
    (budgetS q N) (budgetC q N b) α γ hP0 hR0 hS0 hh0 hα hγ hsP hsR hsS hsh hrow
  linarith

/-! ### K4-fin from 81 (§3(b)) -/

theorem c1_81 (q : ℚ) (hq : 81 ≤ q) : q + 2 ≤ 83 / 81 * q := by linarith

theorem D_81 (q : ℚ) (hq : 81 ≤ q) : (q + 2) * (q + 1) ≤ 6806 / 6561 * q ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show (0 : ℚ) ≤ 245 * q + 162 by linarith)]

theorem aQ_ge81 (q : ℕ) (hq : (81 : ℚ) ≤ q) : 131200 / 531441 * (q : ℚ) ^ 2 ≤ aQ q := by
  unfold aQ
  rw [le_div_iff₀ (by positivity)]
  have h1 : (80 : ℚ) * q ≤ 81 * ((q : ℚ) - 1) := by linarith
  have h2 : (6560 : ℚ) * (q : ℚ) ^ 2 ≤ 6561 * ((q : ℚ) ^ 2 - 1) := by nlinarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  linarith

/-- **K4-fin from 81** (statement `K4FinBound81`). -/
theorem k4FinBound81 : K4FinBound81 := by
  intro q N hq hodd A hA
  have hq' : (81 : ℚ) ≤ q := by exact_mod_cast hq
  have h := k4_param (by omega) hodd hA (83 / 81) (6806 / 6561) (131200 / 531441) 27 (1 / 9)
    (9 / 20) (54 / 100) (c1_81 q hq') (D_81 q hq') (by norm_num) (aQ_ge81 q hq') (by norm_num)
    (by norm_num) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith

end Can464.K4Rest
