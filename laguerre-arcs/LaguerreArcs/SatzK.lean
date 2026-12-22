/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Moments
public import LaguerreArcs.Arith
public import LaguerreArcs.Corollary

/-!
# Satz K and its corollaries

**Satz K.** A Laguerre plane of odd order `q` (index-1 orthogonal array of strength 3 with `q + 1`
columns) with a `(q + 1)`-arc has `q ≤ 5`.

Proof: fix `g = 0` and `P = (g, K g)`. Steps 1, 2, 4 (`Moments.lean`) and Lemma P (`parity`) give
the hypotheses of `arith_core` for `k = kk g K`, `t = tt L g K` on the circles not through `P`;
its conclusion `4 Σ C(k, 3) ≤ Σ C(k, 2)` reads `4 C(q, 3) ≤ C(q, 2) (q − 1)`, so `q ≤ 5`
(`le_five_of_choose`). The case `q ≤ 5` needs nothing; otherwise `q ≥ 7 ≥ 2`.

The corollaries follow with `Corollary.lean`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

/-- **Satz K.** -/
theorem satz_k : ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
    ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5 := by
  intro q hodd L hL K hK
  by_contra h5
  have hq : 2 ≤ q := by omega
  set g : Fin (q + 1) := 0
  have key := arith_core (offP L g K) (kk g K) (tt L g K)
    (fun E hE => by
      have hEg : E g ≠ K g := (mem_filter.1 hE).2
      have := card_agr_le_three hK (mem_filter.1 hE).1
      rw [agr_eq_filter_erase hEg] at this
      exact this)
    (fun E hE => parity hL hq hodd hK (mem_filter.1 hE).1 (mem_filter.1 hE).2)
    ((sum_tt_le hL hq hK g).trans (sum_kk hL hq g).ge)
    ((sum_choose_two_kk hL hq g).trans_le (le_sum_choose_two_tt hL hq hodd hK g))
    ((sum_choose_three_tt_le hL hq hodd hK g).trans (sum_choose_three_kk hL hq hK g).ge)
    ((sum_tt_mul_kk_le hL hq hK g).trans (sum_kk hL hq g).ge)
  rw [sum_choose_three_kk hL hq hK g, sum_choose_two_kk hL hq g] at key
  exact h5 (le_five_of_choose key)

/-- **Corollary 2.** For odd `q ≥ 7` there is no index-1 orthogonal array of strength 4 with
`q + 2` columns over `q` symbols. -/
theorem no_oa_four_proof : ∀ (q : ℕ), Odd q → 7 ≤ q → ∀ C : Finset (Fin (q + 2) → Fin q),
    ¬ IsOA 4 C :=
  no_oa_four_of_no_arc satz_k

/-- **Corollary 3.** For odd `q ≥ 7` an index-1 orthogonal array of strength `t ≥ 4` over `q`
symbols has at most `q + t − 3` columns. -/
theorem oa_length_le_proof : ∀ (q t n : ℕ), Odd q → 7 ≤ q → 4 ≤ t →
    ∀ C : Finset (Fin n → Fin q), IsOA t C → n ≤ q + t - 3 :=
  oa_length_le_of_no_arc satz_k

end LaguerreArcs
