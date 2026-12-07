/-
Statement file for the rest of K4 (table R1 "Untergrenze", exponent 3/2) of
`Justus42/covering-arrays-theory`, commissioned by `docs/fernziel/AUFTRAG_LEAN_K4_REST.md`
(06.12.2026). Sources of the mathematics: `docs/manuskript/R1_K4_BEWEIS.tex`,
`docs/fernziel/R1_ELEGANZ_CHATGPT.md` §3(b) (threshold 81) and §4 (corollary, fibres),
review `R1_ELEGANZ_GEGENLESE_CLAUDE.md`, limit form `R1_EXPONENT_32_CHATGPT.md` §5.4.

Form: the claims are stated as propositions (`def … : Prop`), as in `K4Challenge.lean`; the build
workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only once a
theorem of exactly this type exists without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate is restated with the
same text as in `Challenge.lean`; the check file shows that it is the same (`Iff.rfl`).
-/
module

public import Mathlib

/-!
# The rest of K4: threshold 81, corollary for strength `t`, limit form

Conventions as in `K4Challenge.lean`: rows `A : Fin N → Fin k → Fin q`, **repeated rows allowed**;
`N − q^t` is computed in `ℚ`; no roots, no limits.

* K4-fin from 81 (§3(b)): for odd `q ≥ 81` and every `CA(N; 3, q + 2, q)`: `q³ < 9 (N − q³)²`.
* Corollary (§4): for `t ≥ 3`, odd `q ≥ 81`, `k ≥ q + t − 1` and every `CA(N; t, k, q)`:
  `q^(2t−3) < 9 (N − q^t)²`, i.e. `N − q^t > q^(t − 3/2)/3`.
* Limit form, root-free (§5.4): for rational `x, α, γ > 0` with `(2000/729) x⁴ < α⁴`,
  `(5/3) x² < γ²`, `α + γ < 1` there is `q₀` such that every `CA(N; 3, q + 2, q)` with odd
  `q ≥ q₀` has `x² q³ < (N − q³)²`. This is
  `liminf (N − q³)/q^{3/2} ≥ [(2000/729)^{1/4} + √(5/3)]^{−1}` without roots and without `liminf`.
-/

@[expose] public section

namespace Can464.K4Rest

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- **K4-fin from 81** (`R1_ELEGANZ_CHATGPT.md` §3(b)): for every odd `q ≥ 81` and every
`CA(N; 3, q + 2, q)` (repeated rows allowed): `q³ < 9 (N − q³)²`. -/
def K4FinBound81 : Prop :=
  ∀ (q N : ℕ), 81 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      (q : ℚ) ^ 3 < 9 * ((N : ℚ) - (q : ℚ) ^ 3) ^ 2

/-- **Corollary** (`R1_ELEGANZ_CHATGPT.md` §4.1): for every `t ≥ 3`, every odd `q ≥ 81`, every
`k ≥ q + t − 1` and every `CA(N; t, k, q)` (repeated rows allowed): `q^(2t−3) < 9 (N − q^t)²`,
equivalently `N − q^t > q^(t − 3/2)/3`. -/
def K4Corollary : Prop :=
  ∀ (t q k N : ℕ), 3 ≤ t → 81 ≤ q → Odd q → q + t - 1 ≤ k →
    ∀ A : Fin N → Fin k → Fin q, IsCoveringArray N t k q A →
      (q : ℚ) ^ (2 * t - 3) < 9 * ((N : ℚ) - (q : ℚ) ^ t) ^ 2

/-- **Limit form, root-free** (`R1_EXPONENT_32_CHATGPT.md` §5.4): for rational `x, α, γ > 0`
with `(2000/729) x⁴ < α⁴`, `(5/3) x² < γ²` and `α + γ < 1` there is `q₀` such that for every odd
`q ≥ q₀` and every `CA(N; 3, q + 2, q)` (repeated rows allowed): `x² q³ < (N − q³)²`. -/
def K4LimitBound : Prop :=
  ∀ x : ℚ, 0 < x → ∀ α γ : ℚ, 0 < α → 0 < γ →
    2000 / 729 * x ^ 4 < α ^ 4 → 5 / 3 * x ^ 2 < γ ^ 2 → α + γ < 1 →
      ∃ q₀ : ℕ, ∀ (q N : ℕ), q₀ ≤ q → Odd q →
        ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
          x ^ 2 * (q : ℚ) ^ 3 < ((N : ℚ) - (q : ℚ) ^ 3) ^ 2

end Can464.K4Rest
