/-
Proof of `K4LimitBound` of `K4RestChallenge.lean` (limit form of K4, root-free), commissioned by
`Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K4_REST.md`. Source:
`R1_EXPONENT_32_CHATGPT.md` §5.4, with explicit error terms instead of `o(1)`.

Route: the parametrised chain `k4_param` (`K4RestChain.lean`) with `κ = x²` and constants depending
on one rational `ε ∈ (0, 1/2)`, valid for every `q` with `ε q ≥ 1`, `q ≥ 2`:
`q + 2 ≤ (1 + 2ε) q`, `(q + 2)(q + 1) ≤ (1 + 4ε) q²`, `A_q ≥ ((1 − 2ε)/4) q²`, and `θ = 1/ε`
(so `θ d ≤ q²` once `q ≥ x²/ε²`). The two rational conditions of `k4_param` become
`(Ca)  2 (5(1 + 4ε)/6)³ ((1 + 4ε)/3) x⁴ ≤ 9 α⁴ ((1 − 2ε)/4)³`,
`(Cg)  (1 + 2ε)(1 + ε)((5/4)(1 + 4ε) x² + 3ε/2) ≤ 3 γ² (1 − 2ε)/4`.
At `ε = 0` they read `(2000/729) x⁴ ≤ α⁴` and `(5/3) x² ≤ γ²` (the budget quotients `1, 1/3, 5/6, 5/4`
and `A/q² → 1/4` of §5.4); both sides are polynomials in `ε`, so the strict hypotheses give an
`ε > 0` for which both hold (`exists_eps`, continuity at `0`). Then
`q₀ = ⌈1/ε⌉ + ⌈x²/ε²⌉ + 3`.
-/
module

public import Mathlib
public import Can464.K3FinChallenge
public import Can464.K4RestChallenge
public import Can464.K4RestChain

@[expose] public section

namespace Can464.K4Rest

open Filter Topology Can464.K3Fin

/-- The two constant conditions hold for some small `ε > 0` (continuity at `ε = 0`). -/
theorem exists_eps (x α γ : ℚ) (ha : 2000 / 729 * x ^ 4 < α ^ 4) (hg : 5 / 3 * x ^ 2 < γ ^ 2) :
    ∃ ε : ℚ, 0 < ε ∧ ε < 1 / 2 ∧
      2 * (5 * (1 + 4 * ε) / 6) ^ 3 * ((1 + 4 * ε) / 3) * (x ^ 2) ^ 2
        ≤ 9 * α ^ 4 * ((1 - 2 * ε) / 4) ^ 3 ∧
      (1 + 2 * ε) * (1 + ε) * (5 * (1 + 4 * ε) / 4 * x ^ 2 + 3 * ε / 2)
        ≤ 3 * γ ^ 2 * ((1 - 2 * ε) / 4) := by
  set f1 : ℚ → ℚ := fun ε => 9 * α ^ 4 * ((1 - 2 * ε) / 4) ^ 3
    - 2 * (5 * (1 + 4 * ε) / 6) ^ 3 * ((1 + 4 * ε) / 3) * (x ^ 2) ^ 2 with hf1
  set f2 : ℚ → ℚ := fun ε => 3 * γ ^ 2 * ((1 - 2 * ε) / 4)
    - (1 + 2 * ε) * (1 + ε) * (5 * (1 + 4 * ε) / 4 * x ^ 2 + 3 * ε / 2) with hf2
  have hc1 : Continuous f1 := by
    rw [hf1]
    fun_prop
  have hc2 : Continuous f2 := by
    rw [hf2]
    fun_prop
  have h10 : 0 < f1 0 := by
    have e : f1 0 = 9 / 64 * (α ^ 4 - 2000 / 729 * x ^ 4) := by
      rw [hf1]
      ring
    rw [e]
    have : 0 < α ^ 4 - 2000 / 729 * x ^ 4 := by linarith
    positivity
  have h20 : 0 < f2 0 := by
    have e : f2 0 = 3 / 4 * (γ ^ 2 - 5 / 3 * x ^ 2) := by
      rw [hf2]
      ring
    rw [e]
    have : 0 < γ ^ 2 - 5 / 3 * x ^ 2 := by linarith
    positivity
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℚ), 0 < f1 ε := hc1.continuousAt.eventually (lt_mem_nhds h10)
  have e2 : ∀ᶠ ε in 𝓝 (0 : ℚ), 0 < f2 ε := hc2.continuousAt.eventually (lt_mem_nhds h20)
  have e3 : ∀ᶠ ε in 𝓝 (0 : ℚ), ε < 1 / 2 := gt_mem_nhds (by norm_num)
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℚ), 0 < ε := eventually_mem_nhdsWithin
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℚ), 0 < ε ∧ (0 < f1 ε ∧ 0 < f2 ε ∧ ε < 1 / 2) :=
    e0.and ((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε, h1, h2, h3⟩ := e4.exists
  refine ⟨ε, hε, h3, ?_, ?_⟩
  · have := h1
    rw [hf1] at this
    simp only at this
    linarith
  · have := h2
    rw [hf2] at this
    simp only at this
    linarith

/-- **Limit form of K4, root-free** (statement `K4LimitBound`). -/
theorem k4LimitBound : K4LimitBound := by
  intro x _hx α γ hα hγ ha hg hαγ
  obtain ⟨ε, hε, hε2, Ca, Cg⟩ := exists_eps x α γ ha hg
  refine ⟨⌈1 / ε⌉₊ + ⌈x ^ 2 / ε ^ 2⌉₊ + 3, ?_⟩
  intro q N hq hodd A hA
  have hq3 : 3 ≤ q := by omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hq1 : (1 / ε : ℚ) ≤ q := by
    have h1 := Nat.le_ceil (1 / ε)
    have h2 : (⌈1 / ε⌉₊ : ℚ) ≤ q := by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ q by omega)
    linarith
  have hq2 : (x ^ 2 / ε ^ 2 : ℚ) ≤ q := by
    have h1 := Nat.le_ceil (x ^ 2 / ε ^ 2)
    have h2 : (⌈x ^ 2 / ε ^ 2⌉₊ : ℚ) ≤ q := by
      exact_mod_cast (show ⌈x ^ 2 / ε ^ 2⌉₊ ≤ q by omega)
    linarith
  have hεq : 1 ≤ ε * q := by
    rw [div_le_iff₀ hε] at hq1
    linarith
  have hεqq : (q : ℚ) ≤ ε * q * q := by
    have := mul_le_mul_of_nonneg_right hεq (show (0 : ℚ) ≤ q by positivity)
    linarith
  have hc1 : (q : ℚ) + 2 ≤ (1 + 2 * ε) * q := by
    have e : (1 + 2 * ε) * (q : ℚ) = q + 2 * (ε * q) := by ring
    linarith
  have hD : ((q : ℚ) + 2) * ((q : ℚ) + 1) ≤ (1 + 4 * ε) * (q : ℚ) ^ 2 := by
    have e : (1 + 4 * ε) * (q : ℚ) ^ 2 = (q : ℚ) ^ 2 + 4 * (ε * q * q) := by ring
    nlinarith
  have hAq : (1 - 2 * ε) / 4 * (q : ℚ) ^ 2 ≤ aQ q := by
    unfold aQ
    rw [le_div_iff₀ (by positivity)]
    have h3 : (q : ℚ) ^ 2 ≤ ε * q * (q : ℚ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hεq (show (0 : ℚ) ≤ (q : ℚ) ^ 2 by positivity)
      linarith
    have e : (1 - 2 * ε) / 4 * (q : ℚ) ^ 2 * (4 * q)
        = (q : ℚ) ^ 3 - 2 * (ε * q * (q : ℚ) ^ 2) := by ring
    rw [e]
    nlinarith
  have hθκ : (1 / ε) ^ 2 * x ^ 2 ≤ q := by
    have e : (1 / ε) ^ 2 * x ^ 2 = x ^ 2 / ε ^ 2 := by ring
    rw [e]
    exact hq2
  have Cg' : (1 + 2 * ε) * (1 + 1 / (1 / ε)) * (5 * (1 + 4 * ε) / 4 * x ^ 2 + 3 / (2 * (1 / ε)))
      ≤ 3 * γ ^ 2 * ((1 - 2 * ε) / 4) := by
    have e2 : (3 : ℚ) / (2 * (1 / ε)) = 3 * ε / 2 := by
      field_simp
    rw [one_div_one_div, e2]
    exact Cg
  exact k4_param hq3 hodd hA (1 + 2 * ε) (1 + 4 * ε) ((1 - 2 * ε) / 4) (1 / ε) (x ^ 2) α γ
    hc1 hD (by linarith) hAq (by positivity) (by positivity) hθκ hα.le hγ.le hαγ Ca Cg'

end Can464.K4Rest
