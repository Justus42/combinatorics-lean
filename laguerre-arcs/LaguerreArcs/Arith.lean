/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Steps 3 and 5 of Satz K: the arithmetic (Dot 3)

For two functions `k`, `t` on a finite family with `k ≤ 3`, equal parities and

* `Σ t ≤ Σ k`, `Σ C(k, 2) ≤ Σ C(t, 2)`, `Σ C(t, 3) ≤ Σ C(k, 3)` (moments, steps 1 and 2),
* `Σ t k ≤ Σ k` (mixed moment, step 4),

`arith_core` derives `4 Σ C(k, 3) ≤ Σ C(k, 2)`. The proof is that of steps 3 and 5 of
`T4_X_EBENE_FABLE.md`: with `f(n) = [n odd] − n + 2 C(n, 2) − 4 C(n, 3)` (`≤ 0`, `= 0` exactly for
`n ≤ 3`) the moment inequalities force `t ≤ 3` and equality of all three moments. Then
`(t − k)² ≤ 4 ([k ≥ 2] + [t ≥ 2])` pointwise; summed, with `Σ t k ≤ Σ k`, this gives the bound.
Only inequalities between the moments are needed (equality follows), which is why the proof of
Satz K below uses lower bounds for pairs (V(b)) and upper bounds for triples (F3) only.

`le_five_of_choose`: `4 C(q, 3) ≤ C(q, 2) (q − 1)` implies `q ≤ 5`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose n 2
  simp [Nat.descFactorial_succ, Nat.factorial] at this
  linarith

theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ, Nat.factorial] at this
  linarith

/-- `[n odd] + 2 C(n, 2) ≤ n + 4 C(n, 3)` (`f(n) ≤ 0`). -/
theorem f_le (n : ℕ) : n % 2 + 2 * n.choose 2 ≤ n + 4 * n.choose 3 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · have h2 := two_mul_choose_two n
    have h3 := six_mul_choose_three n
    have hm : n % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt n (by norm_num))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega] at h2 h3
    nlinarith

/-- `f(n) = 0` only for `n ≤ 3`. -/
theorem le_three_of_f_eq {n : ℕ} (h : n % 2 + 2 * n.choose 2 = n + 4 * n.choose 3) : n ≤ 3 := by
  by_contra hn
  have h2 := two_mul_choose_two n
  have h3 := six_mul_choose_three n
  have hm : n % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt n (by norm_num))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 1 = m + 3 by omega,
    show m + 4 - 2 = m + 2 by omega] at h2 h3
  nlinarith

/-- Pointwise `(t − k)² ≤ 4 ([k ≥ 2] + [t ≥ 2])` for `t, k ≤ 3` of equal parity, written without
subtraction (`n² = n + 2 C(n, 2)`). -/
theorem pointwise {x y : ℕ} (hx : x ≤ 3) (hy : y ≤ 3) (h : x % 2 = y % 2) :
    x + y + 8 * y.choose 3 + 8 * x.choose 3 ≤ 2 * y.choose 2 + 2 * x.choose 2 + 2 * (x * y) := by
  revert h
  interval_cases x <;> interval_cases y <;> decide

/-- **Steps 3 and 5.** -/
theorem arith_core {ι : Type*} (E : Finset ι) (k t : ι → ℕ) (hk : ∀ e ∈ E, k e ≤ 3)
    (hpar : ∀ e ∈ E, t e % 2 = k e % 2)
    (h1 : ∑ e ∈ E, t e ≤ ∑ e ∈ E, k e)
    (h2 : ∑ e ∈ E, (k e).choose 2 ≤ ∑ e ∈ E, (t e).choose 2)
    (h3 : ∑ e ∈ E, (t e).choose 3 ≤ ∑ e ∈ E, (k e).choose 3)
    (hX : ∑ e ∈ E, t e * k e ≤ ∑ e ∈ E, k e) :
    4 * ∑ e ∈ E, (k e).choose 3 ≤ ∑ e ∈ E, (k e).choose 2 := by
  -- `f(k) = 0` for `k ≤ 3`
  have hfk : ∑ e ∈ E, (k e % 2 + 2 * (k e).choose 2) = ∑ e ∈ E, (k e + 4 * (k e).choose 3) :=
    sum_congr rfl fun e he => by
      have := hk e he
      generalize k e = n at *
      interval_cases n <;> decide
  have hodd : ∑ e ∈ E, t e % 2 = ∑ e ∈ E, k e % 2 := sum_congr rfl hpar
  have hft : ∀ e ∈ E, t e % 2 + 2 * (t e).choose 2 ≤ t e + 4 * (t e).choose 3 :=
    fun e _ => f_le (t e)
  have hsum_le := sum_le_sum hft
  simp only [sum_add_distrib, ← mul_sum] at hfk hsum_le
  -- the chain of inequalities closes: `Σ f(t) = 0`
  have heq : ∑ e ∈ E, (t e % 2 + 2 * (t e).choose 2) = ∑ e ∈ E, (t e + 4 * (t e).choose 3) := by
    simp only [sum_add_distrib, ← mul_sum]
    omega
  have ht3 : ∀ e ∈ E, t e ≤ 3 := fun e he =>
    le_three_of_f_eq ((sum_eq_sum_iff_of_le hft).1 heq e he)
  have hm1 : ∑ e ∈ E, t e = ∑ e ∈ E, k e := by omega
  have hm2 : ∑ e ∈ E, (t e).choose 2 = ∑ e ∈ E, (k e).choose 2 := by omega
  have hm3 : ∑ e ∈ E, (t e).choose 3 = ∑ e ∈ E, (k e).choose 3 := by omega
  -- pointwise `(t − k)² ≤ 4 ([k ≥ 2] + [t ≥ 2])`, written without subtraction
  have hpt : ∀ e ∈ E, t e + k e + 8 * (k e).choose 3 + 8 * (t e).choose 3 ≤
      2 * (k e).choose 2 + 2 * (t e).choose 2 + 2 * (t e * k e) :=
    fun e he => pointwise (ht3 e he) (hk e he) (hpar e he)
  have hs := sum_le_sum hpt
  simp only [sum_add_distrib, ← mul_sum] at hs
  omega

/-- `4 C(q, 3) ≤ C(q, 2) (q − 1)` implies `q ≤ 5`. -/
theorem le_five_of_choose {q : ℕ} (h : 4 * q.choose 3 ≤ q.choose 2 * (q - 1)) : q ≤ 5 := by
  by_contra hq
  have h2 := two_mul_choose_two q
  have h3 := six_mul_choose_three q
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 6 := ⟨q - 6, by omega⟩
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega] at h h2 h3
  nlinarith

end LaguerreArcs
