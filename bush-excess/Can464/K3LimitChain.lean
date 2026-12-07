/-
Proof of `K3Bound` (K3, version (c)) of `K3LimitChallenge.lean`, commissioned by
`Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_C.md`. Route:
`docs/fernziel/K3_POLYNOM_CHATGPT.md` §3, from `K3FinBound` (stage B, `K3FinChain.lean`).

* `c ≤ 0`: `d ≥ 0` (`q₀ = 3`).
* `0 < c < 9/4`: `λ = 1 − 4c/9`, integers `M > 36/λ`, `β > 12/λ`, `ε = 1/M`, `b = βq`,
  `η = λ/216`, `Y = ηq²`. `K > c` (3.1) via `∏(1 − a_i) ≥ 1 − Σ a_i` (`param_bound`).
* Assume `d⁵ < c q⁷` for some odd `q ≥ q₀`. Then `d ≤ q²`, the coarse budgets (3.3), the sharp
  `C_b` (3.5), `A_q` (3.6), the power comparisons (3.8), (3.9) with the conditions (3.7) on `q₀`;
  `K3FinBound` gives `36 (1 − 3ε)³ (1/4 − 3η)² q⁷ ≤ P³ d⁵` with `P = (1 + 1/β)(1 + η)`, against
  `d⁵ < c q⁷` and `K > c`.
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K3FinChain
public import Can464.K3LimitChallenge

@[expose] public section

namespace Can464.K3Limit

open Can464.K3Fin

/-! ### Binomial coefficients as polynomials -/

theorem choose_two_eq (q : ℕ) : (((q + 2).choose 2 : ℕ) : ℚ) = ((q : ℚ) + 2) * ((q : ℚ) + 1) / 2 := by
  have h : (q + 2) * (q + 1).choose 1 = (q + 2).choose 2 * 2 := Nat.add_one_mul_choose_eq (q + 1) 1
  rw [Nat.choose_one_right] at h
  have h' : ((q : ℚ) + 2) * ((q : ℚ) + 1) = (((q + 2).choose 2 : ℕ) : ℚ) * 2 := by
    exact_mod_cast h
  linarith

theorem choose_three_eq (q : ℕ) :
    (((q + 2).choose 3 : ℕ) : ℚ) = ((q : ℚ) + 2) * ((q : ℚ) + 1) * q / 6 := by
  have h1 : (q + 2) * (q + 1).choose 2 = (q + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (q + 1) 2
  have h2 : (q + 1) * q.choose 1 = (q + 1).choose 2 * 2 := Nat.add_one_mul_choose_eq q 1
  rw [Nat.choose_one_right] at h2
  have h1' : ((q : ℚ) + 2) * (((q + 1).choose 2 : ℕ) : ℚ) = (((q + 2).choose 3 : ℕ) : ℚ) * 3 := by
    exact_mod_cast h1
  have h2' : ((q : ℚ) + 1) * q = (((q + 1).choose 2 : ℕ) : ℚ) * 2 := by
    exact_mod_cast h2
  have h3 : (((q + 1).choose 2 : ℕ) : ℚ) = ((q : ℚ) + 1) * q / 2 := by linarith
  rw [h3] at h1'
  linarith

/-! ### The constant `K > c` (3.1) -/

/-- `x y ≥ x + y − 1` for `x, y ≤ 1`. -/
theorem mul_ge_add_sub_one {x y : ℚ} (hx : x ≤ 1) (hy : y ≤ 1) : x + y - 1 ≤ x * y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- (3.1): with `0 < c`, `λ = 1 − 4c/9`, `λ M > 36`, `λ β > 12`, `η = λ/216`:
`c ((1 + 1/β)(1 + η))³ < 36 (1 − 3/M)³ (1/4 − 3η)²`. -/
theorem param_bound (c M β : ℚ) (hc : 0 < c) (hc9 : c < 9 / 4)
    (hM : 36 < (1 - 4 * c / 9) * M) (hβ : 12 < (1 - 4 * c / 9) * β) :
    c * ((1 + 1 / β) * (1 + (1 - 4 * c / 9) / 216)) ^ 3
      < 36 * (1 - 3 * (1 / M)) ^ 3 * (1 / 4 - 3 * ((1 - 4 * c / 9) / 216)) ^ 2 := by
  set l := 1 - 4 * c / 9 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  have hMpos : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hβpos : 0 < β := by
    by_contra h
    push Not at h
    nlinarith
  set η := l / 216 with hη
  set u := 3 * (1 / M) with hu
  set v := 1 / β with hv
  have hη0 : 0 ≤ η := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  -- `9/M < λ/4`, `3/β < λ/4`
  have hu' : 3 * u < l / 4 := by
    rw [hu]
    have : 9 / M < l / 4 := by
      rw [div_lt_iff₀ hMpos]
      linarith
    calc 3 * (3 * (1 / M)) = 9 / M := by ring
      _ < l / 4 := this
  have hv' : 3 * v < l / 4 := by
    rw [hv]
    have : 3 / β < l / 4 := by
      rw [div_lt_iff₀ hβpos]
      linarith
    calc 3 * (1 / β) = 3 / β := by ring
      _ < l / 4 := this
  have hηs : η < 1 / 216 := by rw [hη]; linarith
  -- lower bound for `a = (1 − u)³ (1 − 12η)²`
  have hu1 : u ≤ 1 := by linarith
  have ha1 : 1 - 3 * u ≤ (1 - u) ^ 3 := by nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hu0]
  have ha2 : 1 - 24 * η ≤ (1 - 12 * η) ^ 2 := by nlinarith [sq_nonneg η]
  have hx0 : 0 ≤ 1 - 3 * u := by linarith
  have hy0 : 0 ≤ 1 - 24 * η := by linarith
  have ha : 1 - 3 * u - 24 * η ≤ (1 - u) ^ 3 * (1 - 12 * η) ^ 2 := by
    have h := mul_le_mul ha1 ha2 hy0 (le_trans hx0 ha1)
    have h' := mul_ge_add_sub_one (show 1 - 3 * u ≤ 1 by linarith) (show 1 - 24 * η ≤ 1 by linarith)
    linarith
  -- `P³ Q ≤ 1` with `Q = (1 − 3v)(1 − 3η)`
  have hq1 : (1 + v) ^ 3 * (1 - 3 * v) ≤ 1 := by
    nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hv0, mul_nonneg (sq_nonneg v) (sq_nonneg v)]
  have hq2 : (1 + η) ^ 3 * (1 - 3 * η) ≤ 1 := by
    nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) hη0, mul_nonneg (sq_nonneg η) (sq_nonneg η)]
  have hv3 : 0 < 1 - 3 * v := by linarith
  have hη3 : 0 < 1 - 3 * η := by linarith
  set Q := (1 - 3 * v) * (1 - 3 * η) with hQ
  have hQ0 : 0 < Q := mul_pos hv3 hη3
  have hPQ : ((1 + v) * (1 + η)) ^ 3 * Q ≤ 1 := by
    have e : ((1 + v) * (1 + η)) ^ 3 * Q
        = ((1 + v) ^ 3 * (1 - 3 * v)) * ((1 + η) ^ 3 * (1 - 3 * η)) := by
      rw [hQ]; ring
    rw [e]
    have h0 : 0 ≤ (1 + η) ^ 3 * (1 - 3 * η) := by positivity
    calc ((1 + v) ^ 3 * (1 - 3 * v)) * ((1 + η) ^ 3 * (1 - 3 * η))
        ≤ 1 * ((1 + η) ^ 3 * (1 - 3 * η)) := mul_le_mul_of_nonneg_right hq1 h0
      _ ≤ 1 := by linarith
  -- `a Q ≥ 1 − 3u − 24η − 3v − 3η > 1 − λ = 4c/9`
  have haQ : 1 - 3 * u - 24 * η - 3 * v - 3 * η ≤ (1 - u) ^ 3 * (1 - 12 * η) ^ 2 * Q := by
    set a := (1 - u) ^ 3 * (1 - 12 * η) ^ 2
    have hQ' : a * Q = (a * (1 - 3 * v)) * (1 - 3 * η) := by rw [hQ]; ring
    have h1 : (1 - 3 * u - 24 * η) * (1 - 3 * v) ≤ a * (1 - 3 * v) :=
      mul_le_mul_of_nonneg_right ha hv3.le
    have h2 := mul_ge_add_sub_one (show 1 - 3 * u - 24 * η ≤ 1 by linarith)
      (show 1 - 3 * v ≤ 1 by linarith)
    have h3 : (1 - 3 * u - 24 * η - 3 * v) * (1 - 3 * η) ≤ (a * (1 - 3 * v)) * (1 - 3 * η) :=
      mul_le_mul_of_nonneg_right (by linarith) hη3.le
    have h4 := mul_ge_add_sub_one (show 1 - 3 * u - 24 * η - 3 * v ≤ 1 by linarith)
      (show 1 - 3 * η ≤ 1 by linarith)
    rw [hQ']
    linarith
  have hcQ : 4 * c / 9 < (1 - u) ^ 3 * (1 - 12 * η) ^ 2 * Q := by
    have : 4 * c / 9 = 1 - l := by rw [hl]; ring
    rw [this]
    have : 27 * η = l / 8 := by rw [hη]; ring
    linarith
  -- assemble
  have hfin : c * ((1 + v) * (1 + η)) ^ 3 * Q < 36 * (1 - u) ^ 3 * (1 / 4 - 3 * η) ^ 2 * Q := by
    have e : 36 * (1 - u) ^ 3 * (1 / 4 - 3 * η) ^ 2 * Q
        = 9 / 4 * ((1 - u) ^ 3 * (1 - 12 * η) ^ 2 * Q) := by ring
    rw [e]
    have : c * ((1 + v) * (1 + η)) ^ 3 * Q ≤ c := by
      have := mul_le_mul_of_nonneg_left hPQ hc.le
      linarith
    linarith
  have h := lt_of_mul_lt_mul_right hfin hQ0.le
  have e : 1 - 3 * (1 / M) = 1 - u := by rw [hu]
  rw [e]
  exact h

/-! ### Uniform estimates under `0 ≤ d ≤ q²` (§3.2) -/

section Estimates

variable {q N : ℕ}

theorem N_ge (hd0 : 0 ≤ excessD q N) : (q : ℚ) ^ 3 ≤ N := by
  unfold excessD at hd0
  linarith

/-- (3.3), first bound: `B_S ≤ 4d`. -/
theorem budgetS_le (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) (hdq : excessD q N ≤ (q : ℚ) ^ 2) :
    budgetS q N ≤ 4 * excessD q N := by
  have hNq := N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  set d := excessD q N
  unfold budgetS
  rw [div_le_iff₀ hN]
  have h0 : ((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d) ≤ ((q : ℚ) + 2) * (2 * (q : ℚ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : ((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d) ≤ 4 * (q : ℚ) ^ 3 := by
    have : ((q : ℚ) + 2) * (2 * (q : ℚ) ^ 2) ≤ 4 * (q : ℚ) ^ 3 := by
      have h2 : 4 * (q : ℚ) ^ 2 ≤ 2 * (q : ℚ) ^ 2 * q := by
        have := mul_le_mul_of_nonneg_left (show (2 : ℚ) ≤ q by linarith)
          (show (0 : ℚ) ≤ 2 * (q : ℚ) ^ 2 by positivity)
        linarith
      nlinarith
    linarith
  calc ((q : ℚ) + 2) * d * ((q : ℚ) ^ 2 + d) = d * (((q : ℚ) + 2) * ((q : ℚ) ^ 2 + d)) := by
        ring
    _ ≤ d * (4 * (q : ℚ) ^ 3) := mul_le_mul_of_nonneg_left h1 hd0
    _ ≤ d * (4 * N) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = 4 * d * N := by ring

theorem k2_le (hq : (3 : ℚ) ≤ q) : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ 3 * (q : ℚ) ^ 2 := by
  nlinarith

/-- (3.3), second bound: `B_R ≤ d`. -/
theorem budgetR_le (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) :
    budgetR q N ≤ excessD q N := by
  have hNq := N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  set d := excessD q N
  unfold budgetR
  rw [choose_three_eq, div_le_iff₀ hN]
  have h1 : ((q : ℚ) + 2) * ((q : ℚ) + 1) * q ≤ 3 * (q : ℚ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right (k2_le hq) (show (0 : ℚ) ≤ q by positivity)
    nlinarith
  have h2 : ((q : ℚ) + 2) * ((q : ℚ) + 1) * q ≤ 3 * N := by linarith
  have := mul_le_mul_of_nonneg_left h2 hd0
  nlinarith

theorem budgetR_nonneg (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) : 0 ≤ budgetR q N := by
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) (N_ge hd0)
  unfold budgetR
  exact div_nonneg (mul_nonneg (by positivity) hd0) hN.le

/-- (3.3), third bound: `B_b ≤ 2(1 + β) d` for `b = βq`. -/
theorem budgetB_le (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) (β : ℚ) (hβ : 0 ≤ β) :
    budgetB q N (β * q) ≤ 2 * (1 + β) * excessD q N := by
  have hNq := N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  set d := excessD q N
  unfold budgetB
  rw [choose_two_eq, div_le_iff₀ hN]
  have h1 : ((q : ℚ) + β * q) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2)
      ≤ 2 * (1 + β) * (q : ℚ) ^ 3 := by
    have e : ((q : ℚ) + β * q) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2)
        = (1 + β) * q * (((q : ℚ) + 2) * ((q : ℚ) + 1)) / 2 := by ring
    rw [e]
    have h0 : 0 ≤ (1 + β) * (q : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_left (k2_le hq) h0
    have h3 : 0 ≤ (1 + β) * (q : ℚ) ^ 3 := by positivity
    nlinarith
  have h2 : 2 * (1 + β) * (q : ℚ) ^ 3 ≤ 2 * (1 + β) * N :=
    mul_le_mul_of_nonneg_left hNq (by positivity)
  calc ((q : ℚ) + β * q) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d
      = d * (((q : ℚ) + β * q) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2)) := by ring
    _ ≤ d * (2 * (1 + β) * N) := mul_le_mul_of_nonneg_left (h1.trans h2) hd0
    _ = 2 * (1 + β) * d * N := by ring

theorem budgetB_nonneg (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) (β : ℚ) (hβ : 0 ≤ β) :
    0 ≤ budgetB q N (β * q) := by
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) (N_ge hd0)
  unfold budgetB
  exact div_nonneg (mul_nonneg (by positivity) hd0) hN.le

/-- (3.5): `C_b ≤ (1 + 1/β)(1 + η) d/(2q)` for `b = βq` and `ηq ≥ 5`. -/
theorem budgetC_le (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) (β η : ℚ) (hβ : 0 < β)
    (hη : 0 ≤ η) (hηq : 5 ≤ η * q) :
    budgetC q N (β * q) ≤ (1 + 1 / β) * (1 + η) * excessD q N / (2 * q) := by
  have hNq := N_ge hd0
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) hNq
  have hqpos : (0 : ℚ) < q := by linarith
  set d := excessD q N
  unfold budgetC
  rw [choose_two_eq]
  have hqb : (q : ℚ) / (β * q) = 1 / β := by field_simp
  rw [hqb]
  have key : ((q : ℚ) + 2) * ((q : ℚ) + 1) * q ≤ (1 + η) * N := by
    have h1 : 3 * (q : ℚ) ^ 2 + 2 * q ≤ η * (q : ℚ) ^ 3 := by
      have h5 : 5 * (q : ℚ) ^ 2 ≤ η * q * (q : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right hηq (by positivity)
      have h6 : 2 * (q : ℚ) ≤ 2 * (q : ℚ) ^ 2 := by nlinarith
      have e : η * q * (q : ℚ) ^ 2 = η * (q : ℚ) ^ 3 := by ring
      linarith
    have h2 : (1 + η) * (q : ℚ) ^ 3 ≤ (1 + η) * N :=
      mul_le_mul_of_nonneg_left hNq (by positivity)
    have e : ((q : ℚ) + 2) * ((q : ℚ) + 1) * q = (q : ℚ) ^ 3 + (3 * (q : ℚ) ^ 2 + 2 * q) := by ring
    have e2 : (1 + η) * (q : ℚ) ^ 3 = (q : ℚ) ^ 3 + η * (q : ℚ) ^ 3 := by ring
    linarith
  rw [div_le_div_iff₀ hN (by positivity)]
  have h0 : 0 ≤ (1 + 1 / β) * d := by positivity
  have := mul_le_mul_of_nonneg_left key h0
  have e1 : (1 + 1 / β) * (((q : ℚ) + 2) * ((q : ℚ) + 1) / 2) * d * (2 * q)
      = (1 + 1 / β) * d * (((q : ℚ) + 2) * ((q : ℚ) + 1) * q) := by ring
  have e2 : (1 + 1 / β) * (1 + η) * d * N = (1 + 1 / β) * d * ((1 + η) * N) := by ring
  rw [e1, e2]
  exact this

theorem budgetC_nonneg (hq : (3 : ℚ) ≤ q) (hd0 : 0 ≤ excessD q N) (β : ℚ) (hβ : 0 < β) :
    0 ≤ budgetC q N (β * q) := by
  have hN : (0 : ℚ) < N := lt_of_lt_of_le (by positivity) (N_ge hd0)
  unfold budgetC
  exact div_nonneg (mul_nonneg (by positivity) hd0) hN.le

end Estimates

/-- (3.6): `A_q ≥ (1/4 − η) q²` for `ηq ≥ 5`. -/
theorem aQ_ge (q : ℕ) (hq : (3 : ℚ) ≤ q) (η : ℚ) (hηq : 5 ≤ η * q) :
    (1 / 4 - η) * (q : ℚ) ^ 2 ≤ aQ q := by
  unfold aQ
  rw [le_div_iff₀ (by positivity)]
  have h1 : 20 * (q : ℚ) ^ 2 ≤ 4 * (η * q) * (q : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hηq (show (0 : ℚ) ≤ 4 * (q : ℚ) ^ 2 by positivity)
    linarith
  have h2 : (q : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith
  have e1 : (1 / 4 - η) * (q : ℚ) ^ 2 * (4 * q) = (q : ℚ) ^ 3 - 4 * (η * q) * (q : ℚ) ^ 2 := by ring
  have e2 : ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) = (q : ℚ) ^ 3 - (q : ℚ) ^ 2 - q + 1 := by ring
  rw [e1, e2]
  linarith

/-- Fifth powers: `x⁵ ≤ y⁵`, `0 ≤ x, y` ⇒ `x ≤ y`. -/
theorem le_of_pow_five {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 5 ≤ y ^ 5) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num : (5 : ℕ) ≠ 0)).mp h

/-- (3.8): `2Md ≤ ηq²` from `d⁵ ≤ 3q⁷` and `η⁵ q ≥ 3(2M)⁵`. -/
theorem two_M_d_le (q d M η : ℚ) (hq : 1 ≤ q) (hd0 : 0 ≤ d) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hd5 : d ^ 5 ≤ 3 * q ^ 7) (hMq : 3 * (2 * M) ^ 5 ≤ η ^ 5 * q) :
    2 * M * d ≤ η * q ^ 2 := by
  refine le_of_pow_five (by positivity) (by positivity) ?_
  have e1 : (2 * M * d) ^ 5 = (2 * M) ^ 5 * d ^ 5 := by ring
  have e2 : (η * q ^ 2) ^ 5 = η ^ 5 * q ^ 3 * q ^ 7 := by ring
  rw [e1, e2]
  have hq3 : q ≤ q ^ 3 := by nlinarith
  have h1 : η ^ 5 * q ≤ η ^ 5 * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
  have h2 : (2 * M) ^ 5 * d ^ 5 ≤ (2 * M) ^ 5 * (3 * q ^ 7) :=
    mul_le_mul_of_nonneg_left hd5 (by positivity)
  have h3 : 3 * (2 * M) ^ 5 * q ^ 7 ≤ η ^ 5 * q ^ 3 * q ^ 7 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- (3.9): `E d⁴ ≤ F q⁶` from `d⁵ ≤ 3q⁷` and `F⁵ q ≥ 3⁴ E⁵`. -/
theorem E_d_le (q d E F : ℚ) (hq : 1 ≤ q) (hd0 : 0 ≤ d) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hd5 : d ^ 5 ≤ 3 * q ^ 7) (hEq : 3 ^ 4 * E ^ 5 ≤ F ^ 5 * q) :
    E * d ^ 4 ≤ F * q ^ 6 := by
  refine le_of_pow_five (by positivity) (by positivity) ?_
  have e1 : (E * d ^ 4) ^ 5 = E ^ 5 * (d ^ 5) ^ 4 := by ring
  have e2 : (F * q ^ 6) ^ 5 = F ^ 5 * q ^ 2 * q ^ 28 := by ring
  rw [e1, e2]
  have hd54 : (d ^ 5) ^ 4 ≤ (3 * q ^ 7) ^ 4 := pow_le_pow_left₀ (by positivity) hd5 4
  have h1 : E ^ 5 * (d ^ 5) ^ 4 ≤ E ^ 5 * (3 * q ^ 7) ^ 4 :=
    mul_le_mul_of_nonneg_left hd54 (by positivity)
  have e3 : E ^ 5 * (3 * q ^ 7) ^ 4 = 3 ^ 4 * E ^ 5 * q ^ 28 := by ring
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have h2 : F ^ 5 * q ≤ F ^ 5 * q ^ 2 := mul_le_mul_of_nonneg_left hq2 (by positivity)
  have h3 : 3 ^ 4 * E ^ 5 * q ^ 28 ≤ F ^ 5 * q ^ 2 * q ^ 28 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- §3.4: from K3-fin (b) and (3.5), (3.10): `36 (1 − 3ε)³ (1/4 − 3η)² q⁷ ≤ P³ d⁵`. -/
theorem final_step (q d P C L u l₀ : ℚ) (hq : 0 < q) (hC0 : 0 ≤ C)
    (hC : C ≤ P * d / (2 * q)) (hu : 0 ≤ u) (hl₀ : 0 ≤ l₀) (hL : l₀ * q ^ 2 ≤ L)
    (hfin : 9 * u ^ 3 * L ^ 2 ≤ 2 * d ^ 2 * C ^ 3) :
    36 * u ^ 3 * l₀ ^ 2 * q ^ 7 ≤ P ^ 3 * d ^ 5 := by
  have hL2 : (l₀ * q ^ 2) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have hC3 : C ^ 3 ≤ (P * d / (2 * q)) ^ 3 := pow_le_pow_left₀ hC0 hC 3
  have key : 9 * u ^ 3 * (l₀ * q ^ 2) ^ 2 ≤ 2 * d ^ 2 * (P * d / (2 * q)) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 9 * u ^ 3)
    have h2 := mul_le_mul_of_nonneg_left hC3 (by positivity : 0 ≤ 2 * d ^ 2)
    linarith
  have e1 : 2 * d ^ 2 * (P * d / (2 * q)) ^ 3 * (4 * q ^ 3) = P ^ 3 * d ^ 5 := by
    field_simp
    ring
  have e2 : 9 * u ^ 3 * (l₀ * q ^ 2) ^ 2 * (4 * q ^ 3) = 36 * u ^ 3 * l₀ ^ 2 * q ^ 7 := by ring
  rw [← e1, ← e2]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-! ### K3, version (c) -/

/-- The case `0 < c`, for one array: if `q` satisfies the conditions (3.7) for the fixed
parameters, then `c q⁷ ≤ d⁵`. -/
theorem core (c M β : ℚ) (hc0 : 0 < c) (hc : c < 9 / 4)
    (hMl : 36 < (1 - 4 * c / 9) * M) (hβl : 12 < (1 - 4 * c / 9) * β)
    (q N : ℕ) (hq3 : 3 ≤ q) (hodd : Odd q) (A : Fin N → Fin (q + 2) → Fin q)
    (hA : IsCoveringArray N 3 (q + 2) q A)
    (hηq : 5 ≤ (1 - 4 * c / 9) / 216 * q)
    (hMq : 3 * (2 * M) ^ 5 ≤ ((1 - 4 * c / 9) / 216) ^ 5 * q)
    (hEq : 3 ^ 4 * (16 * (1 + β) ^ 3) ^ 5
      ≤ (9 * (1 / M) ^ 4 * ((1 - 4 * c / 9) / 216) ^ 3) ^ 5 * q) :
    c * (q : ℚ) ^ 7 ≤ ((N : ℚ) - (q : ℚ) ^ 3) ^ 5 := by
  have hK := param_bound c M β hc0 hc hMl hβl
  set l := 1 - 4 * c / 9 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  have hM36 : 36 < M := by nlinarith
  have hβ12 : 12 < β := by nlinarith
  set η := l / 216 with hη
  have hη0 : 0 < η := by positivity
  have hηs : η < 1 / 216 := by rw [hη]; linarith
  set P := (1 + 1 / β) * (1 + η) with hP
  have hP0 : 0 < P := by positivity
  have hq3' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℚ) < q := by linarith
  have hq7 : (0 : ℚ) < (q : ℚ) ^ 7 := by positivity
  have hd0 := excessD_nonneg (show 1 ≤ q by omega) hA
  have hdN : excessD q N = (N : ℚ) - (q : ℚ) ^ 3 := rfl
  rw [← hdN]
  set d := excessD q N with hddef
  by_contra hcon
  push Not at hcon
  -- (3.2): `d⁵ < 3q⁷`, `d ≤ q²`
  have hd5 : d ^ 5 ≤ 3 * (q : ℚ) ^ 7 := by
    have : c * (q : ℚ) ^ 7 ≤ 3 * (q : ℚ) ^ 7 := mul_le_mul_of_nonneg_right (by linarith) hq7.le
    linarith
  have hdq : d ≤ (q : ℚ) ^ 2 := by
    refine le_of_pow_five hd0 (by positivity) ?_
    have h27 : (27 : ℚ) ≤ (q : ℚ) ^ 3 := by
      calc (27 : ℚ) = 3 ^ 3 := by norm_num
        _ ≤ (q : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq3' 3
    have h1 : 3 * (q : ℚ) ^ 7 ≤ (q : ℚ) ^ 3 * (q : ℚ) ^ 7 :=
      mul_le_mul_of_nonneg_right (by linarith) hq7.le
    have e : ((q : ℚ) ^ 2) ^ 5 = (q : ℚ) ^ 3 * (q : ℚ) ^ 7 := by ring
    rw [e]
    linarith
  -- budgets
  have hBS := budgetS_le hq3' hd0 hdq
  have hBR := budgetR_le hq3' hd0
  have hBR0 := budgetR_nonneg hq3' hd0
  have hBB := budgetB_le hq3' hd0 β (by linarith)
  have hBB0 := budgetB_nonneg hq3' hd0 β (by linarith)
  have hCB := budgetC_le hq3' hd0 β η (by linarith) hη0.le hηq
  have hCB0 := budgetC_nonneg hq3' hd0 β (by linarith)
  have hAQ := aQ_ge q hq3' η hηq
  -- (3.8)
  have hMd := two_M_d_le q d M η (by linarith) hd0 (by linarith) hη0.le hd5 hMq
  have h38 : budgetS q N / (2 * (1 / M)) ≤ η * (q : ℚ) ^ 2 := by
    have e : budgetS q N / (2 * (1 / M)) = budgetS q N * M / 2 := by
      field_simp
    rw [e]
    have : budgetS q N * M ≤ 4 * d * M := mul_le_mul_of_nonneg_right hBS (by linarith)
    linarith
  -- (3.9)
  have h39 : 2 * budgetB q N (β * q) ^ 3 * budgetR q N
      ≤ 9 * (1 / M) ^ 4 * (η * (q : ℚ) ^ 2) ^ 3 := by
    have h1 : 2 * budgetB q N (β * q) ^ 3 * budgetR q N ≤ 16 * (1 + β) ^ 3 * d ^ 4 := by
      have hb3 : budgetB q N (β * q) ^ 3 ≤ (2 * (1 + β) * d) ^ 3 :=
        pow_le_pow_left₀ hBB0 hBB 3
      have := mul_le_mul hb3 hBR hBR0 (by positivity)
      have e : 2 * ((2 * (1 + β) * d) ^ 3 * d) = 16 * (1 + β) ^ 3 * d ^ 4 := by ring
      linarith
    have h2 := E_d_le q d (16 * (1 + β) ^ 3) (9 * (1 / M) ^ 4 * η ^ 3) (by linarith) hd0
      (by positivity) (by positivity) hd5 hEq
    have e : 9 * (1 / M) ^ 4 * η ^ 3 * (q : ℚ) ^ 6 = 9 * (1 / M) ^ 4 * (η * (q : ℚ) ^ 2) ^ 3 := by
      ring
    linarith
  -- (3.10)
  have hL : (1 / 4 - 3 * η) * (q : ℚ) ^ 2 ≤ marginL q N (1 / M) (η * (q : ℚ) ^ 2) := by
    unfold marginL
    linarith
  have hl₀ : 0 < 1 / 4 - 3 * η := by linarith
  have hL0 : 0 < (1 / 4 - 3 * η) * (q : ℚ) ^ 2 := by positivity
  -- K3-fin, version (b)
  have hε3 : 1 / M < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hfin := k3FinBound q N hq3 hodd A hA (1 / M) (β * q) (η * (q : ℚ) ^ 2)
    (by positivity) hε3 (by positivity) (by positivity) h39 (lt_of_lt_of_le hL0 hL)
  have hu : 0 ≤ 1 - 3 * (1 / M) := by
    have : 3 * (1 / M) ≤ 1 := by
      rw [show 3 * (1 / M) = 3 / M by ring, div_le_one (by linarith)]
      linarith
    linarith
  have hmain := final_step q d P (budgetC q N (β * q)) (marginL q N (1 / M) (η * (q : ℚ) ^ 2))
    (1 - 3 * (1 / M)) (1 / 4 - 3 * η) hqpos hCB0 hCB hu hl₀.le hL hfin
  -- contradiction with `K > c`
  have hP3 : P ^ 3 * d ^ 5 < P ^ 3 * (c * (q : ℚ) ^ 7) :=
    mul_lt_mul_of_pos_left hcon (by positivity)
  have hK7 : c * P ^ 3 * (q : ℚ) ^ 7
      < 36 * (1 - 3 * (1 / M)) ^ 3 * (1 / 4 - 3 * η) ^ 2 * (q : ℚ) ^ 7 :=
    mul_lt_mul_of_pos_right hK hq7
  have e : P ^ 3 * (c * (q : ℚ) ^ 7) = c * P ^ 3 * (q : ℚ) ^ 7 := by ring
  linarith

/-- **K3**, version (c) (statement `K3Bound`). -/
theorem k3Bound : K3Bound := by
  intro c hc
  rcases le_or_gt c 0 with hc0 | hc0
  · -- `c ≤ 0`: `d ≥ 0`
    refine ⟨3, fun q hq _ N A hA => ?_⟩
    have hd := excessD_nonneg (show 1 ≤ q by omega) hA
    unfold excessD at hd
    have h1 : c * (q : ℚ) ^ 7 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
    have h2 : 0 ≤ ((N : ℚ) - (q : ℚ) ^ 3) ^ 5 := pow_nonneg hd 5
    linarith
  -- `0 < c < 9/4`: fixed parameters (§3.1) and `q₀` from (3.7)
  set l := 1 - 4 * c / 9 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  obtain ⟨Mn, hMn⟩ := exists_nat_gt (36 / l)
  obtain ⟨βn, hβn⟩ := exists_nat_gt (12 / l)
  have hMl : 36 < l * Mn := by rwa [div_lt_iff₀ hl0, mul_comm] at hMn
  have hβl : 12 < l * βn := by rwa [div_lt_iff₀ hl0, mul_comm] at hβn
  have hη0 : 0 < l / 216 := by positivity
  set E : ℚ := 16 * (1 + (βn : ℚ)) ^ 3 with hE
  set F : ℚ := 9 * (1 / (Mn : ℚ)) ^ 4 * (l / 216) ^ 3 with hF
  have hMpos : (0 : ℚ) < Mn := by nlinarith
  have hF0 : 0 < F := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (5 / (l / 216))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (3 * (2 * (Mn : ℚ)) ^ 5 / (l / 216) ^ 5)
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (3 ^ 4 * E ^ 5 / F ^ 5)
  refine ⟨max (max (max n₁ n₂) n₃) 3, fun q hq hodd N A hA => ?_⟩
  have hq3 : 3 ≤ q := le_trans (le_max_right _ _) hq
  have hq₁ : (n₁ : ℚ) ≤ q := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hq)
  have hq₂ : (n₂ : ℚ) ≤ q := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hq)
  have hq₃ : (n₃ : ℚ) ≤ q := by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hq)
  have hηq : 5 ≤ l / 216 * q := by
    have := le_trans hn₁ hq₁
    rw [div_le_iff₀ hη0] at this
    linarith
  have hMq : 3 * (2 * (Mn : ℚ)) ^ 5 ≤ (l / 216) ^ 5 * q := by
    have := le_trans hn₂ hq₂
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hEq : 3 ^ 4 * E ^ 5 ≤ F ^ 5 * q := by
    have := le_trans hn₃ hq₃
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  exact core c Mn βn hc0 hc hMl hβl q N hq3 hodd A hA hηq hMq hEq

end Can464.K3Limit
