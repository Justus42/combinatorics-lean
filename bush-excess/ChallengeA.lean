/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Strength-three covering arrays beyond Bush's bound: Lemma 1, Theorem A, Corollary B

Statement file (Palomar Challenge) of entry A of the project `bush-excess`. It imports only
Mathlib. The proofs are in `SolutionA.lean` and the folder `Can464/`; `comparator-a.json` names the
five compared theorems.

Manuscript: J. Jeserigk, *A quantitative strengthening of Bush's bound for strength-three covering
arrays*, repository `Justus42/covering-arrays-theory`, `docs/manuskript/r1_manuskript.tex`.
References below name the manuscript's labels.

## Background

A covering array `CA(N; t, k, q)` is an `N × k` array over `q` symbols in which, on any `t` columns,
every one of the `q^t` assignments occurs in at least one row. Thus `N ≥ q^t`, with equality exactly
for an orthogonal array of index one. For odd `q`, Bush (1952) showed that an index-one orthogonal
array of strength three has at most `q + 1` columns, so every `CA(N; 3, q + 2, q)` has `N > q³`.
The theorems below bound the excess `N − q³` from below by a multiple of `q^{3/2}`.

## Conventions

* Rows are given as a function `A : Fin N → Fin k → Fin q`. Two different indices may carry the
  same word, so **repeated rows are allowed**; `N` counts indices.
* `n_J(r|_J)` (`agreeCount`) is the number of row indices that agree with row `r` on every column
  of `J`; `n_i(a)` (`colCount`) the number of rows with symbol `a` in column `i`;
  `e_i(a) = n_i(a) − q²` (`colExcess`), `m_J(r) = n_J(r|_J) − 1` (`tripleExcess`), both in `ℤ`;
  `S(r) = Σ_i e_i(r_i)` (`rowS`), `H(r) = Σ_{|J| = 3} m_J(r)` (`rowH`).
* For an indexed block family `B` (repetitions allowed), `ρ(x)` (`blockDegree`) is the number of
  blocks containing `x`, `T = Σ_b C(|B_b ∩ X|, 3)` (`transversalTriples`) and
  `D = Σ_{x ∈ X} (ρ(x) − (q + 1))` (`transversalExcess`).
* Inequalities with a division are multiplied out (`4q` in Lemma 1); bounds on `N − q^t` are
  computed in `ℚ`; the limit statement of Theorem A is stated without roots and without `liminf`.

## Differences from the manuscript's wording

* Lemma 1 is stated in two parts (`parity_lemma`, `coupling_bound`), each multiplied by `4q`.
* Theorem A's finite part is `q³ < 9 (N − q³)²`; the manuscript's `N − q³ > q^{3/2}/3` follows
  since `N ≥ q³` (not formalized separately).
* Theorem A's limit part is the root-free form `theoremA_limit`, not the `liminf` itself.
-/

@[expose] public section

namespace BushExcess

open Finset

universe u v

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`: for every set `T` of `t` columns and every
assignment `u` of symbols to `T` there is a row `i` with `A i c = u c` for all `c ∈ T`. Rows are
indexed by `Fin N`; two indices may carry the same word, so repeated rows are allowed. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

section Rows

variable {N k q : ℕ}

/-- `n_J(r|_J)`: the number of row indices `s` with `A s i = A r i` for every column `i ∈ J`. -/
def agreeCount (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) : ℕ :=
  (univ.filter fun s => ∀ i ∈ J, A s i = A r i).card

/-- `n_i(a)`: the number of row indices `s` with symbol `a` in column `i`. -/
def colCount (A : Fin N → Fin k → Fin q) (i : Fin k) (a : Fin q) : ℕ :=
  (univ.filter fun s => A s i = a).card

/-- `e_i(a) = n_i(a) − q²` (in `ℤ`). -/
def colExcess (A : Fin N → Fin k → Fin q) (i : Fin k) (a : Fin q) : ℤ :=
  (colCount A i a : ℤ) - (q : ℤ) ^ 2

/-- `m_J(r) = n_J(r|_J) − 1` (in `ℤ`). -/
def tripleExcess (A : Fin N → Fin k → Fin q) (J : Finset (Fin k)) (r : Fin N) : ℤ :=
  (agreeCount A J r : ℤ) - 1

/-- `S(r) = Σ_i e_i(r_i)`, sum over all columns `i`. -/
def rowS (A : Fin N → Fin k → Fin q) (r : Fin N) : ℤ :=
  ∑ i : Fin k, colExcess A i (A r i)

/-- `H(r) = Σ_{|J| = 3} m_J(r)`, sum over all sets `J` of exactly three columns. -/
def rowH (A : Fin N → Fin k → Fin q) (r : Fin N) : ℤ :=
  ∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, tripleExcess A J r

end Rows

section Blocks

variable {P : Type u} {ι : Type v} [Fintype ι] [DecidableEq P]

/-- `ρ(x)`: the number of block indices `b` with `x ∈ B b`. -/
def blockDegree (B : ι → Finset P) (x : P) : ℕ :=
  (univ.filter fun b => x ∈ B b).card

/-- `T = Σ_b C(|B b ∩ X|, 3)`, sum over all block indices `b`. In a projective plane this is the
number of collinear triples of `X`. -/
def transversalTriples (B : ι → Finset P) (X : Finset P) : ℕ :=
  ∑ b : ι, ((B b ∩ X).card).choose 3

/-- `D = Σ_{x ∈ X} (ρ(x) − (q + 1))` (in `ℤ`). -/
def transversalExcess (q : ℕ) (B : ι → Finset P) (X : Finset P) : ℤ :=
  ∑ x ∈ X, ((blockDegree B x : ℤ) - ((q : ℤ) + 1))

end Blocks

/-- **Lemma 1 (Parity and coupling), parity part** (manuscript: Lemma "Parity and coupling",
`lem:parity`; stated for an abstract block family as in its proof). Let `q` be odd. Let `B` be an
indexed family of blocks (repetitions allowed) of size `q + 1` on a set of `q² + q + 1` points
such that every pair of distinct points lies in at least one block, and let `X` be a set of
`q + 2` points. Then `4q · T + 2q · D ≥ q² − 1`, i.e. `T ≥ (q² − 1)/(4q) − D/2`.
Source: `Can464.K3Coupling.ParityLemma`. -/
theorem parity_lemma :
  ∀ (P : Type u) (ι : Type v) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ)
    (B : ι → Finset P) (X : Finset P),
    Odd q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      (q : ℤ) ^ 2 - 1
        ≤ 4 * (q : ℤ) * (transversalTriples B X : ℤ) + 2 * (q : ℤ) * transversalExcess q B X := by
  sorry

/-- **Lemma 1 (Parity and coupling), coupling inequality** (manuscript: Lemma "Parity and
coupling", `lem:parity`, inequality for `H(r)`), multiplied by `4q`. Let `q ≥ 3` be odd. For every
`CA(N; 3, q + 2, q)` (repeated rows allowed) and every row index `r`:
`4q · H(r) + 2q · S(r) ≥ (q − 1)(q² − 1)`, i.e. `H(r) ≥ (q − 1)(q² − 1)/(4q) − S(r)/2`.
Source: `Can464.K3Coupling.CouplingBound`. -/
theorem coupling_bound :
  ∀ (q N : ℕ), 3 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ r : Fin N,
        ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) ≤ 4 * (q : ℤ) * rowH A r + 2 * (q : ℤ) * rowS A r := by
  sorry

/-- **Theorem A, finite part** (manuscript: Theorem A, Section "Proof of Theorem A",
`sec:r1-k4`): for every odd `q ≥ 81` and every `CA(N; 3, q + 2, q)` (repeated rows allowed):
`q³ < 9 (N − q³)²`, computed in `ℚ`. Since `N ≥ q³`, this is `N − q³ > q^{3/2}/3`.
Source: `Can464.K4Rest.K4FinBound81`. -/
theorem theoremA_finite :
  ∀ (q N : ℕ), 81 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      (q : ℚ) ^ 3 < 9 * ((N : ℚ) - (q : ℚ) ^ 3) ^ 2 := by
  sorry

/-- **Theorem A, limit part, root-free** (manuscript: Theorem A, inequality `eq:limit`,
`liminf_{q odd} Δ_q / q^{3/2} ≥ c_* = [(2000/729)^{1/4} + √(5/3)]^{−1}`). Stated without roots
and without `liminf`: for rational `x, α, γ > 0` with `(2000/729) x⁴ < α⁴`, `(5/3) x² < γ²` and
`α + γ < 1` there is `q₀` such that for every odd `q ≥ q₀` and every `CA(N; 3, q + 2, q)`
(repeated rows allowed): `x² q³ < (N − q³)²`. Every rational `x < c_*` admits such `α, γ`, so this
is equivalent to `eq:limit` (the equivalence itself is not formalized).
Why equivalent: positive `α, γ` with `α > (2000/729)^{1/4} x`, `γ > √(5/3) x` and `α + γ < 1`
exist exactly when `x · ((2000/729)^{1/4} + √(5/3)) < 1`, that is `x < c_*`, and then rational
ones exist too. Since `N ≥ q³`, `x² q³ < (N − q³)²` means `Δ_q > x q^{3/2}`. So the theorem says:
for every rational `x < c_*`, eventually `Δ_q / q^{3/2} > x` along odd `q`; hence
`liminf Δ_q / q^{3/2} ≥ c_*`. Conversely, `eq:limit` gives this for every `x < c_*`.
Source: `Can464.K4Rest.K4LimitBound`. -/
theorem theoremA_limit :
  ∀ x : ℚ, 0 < x → ∀ α γ : ℚ, 0 < α → 0 < γ →
    2000 / 729 * x ^ 4 < α ^ 4 → 5 / 3 * x ^ 2 < γ ^ 2 → α + γ < 1 →
      ∃ q₀ : ℕ, ∀ (q N : ℕ), q₀ ≤ q → Odd q →
        ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
          x ^ 2 * (q : ℚ) ^ 3 < ((N : ℚ) - (q : ℚ) ^ 3) ^ 2 := by
  sorry

/-- **Corollary B** (manuscript: Corollary B, Section "Higher strength", `sec:higher`): for every
`t ≥ 3`, every odd `q ≥ 81`, every `k ≥ q + t − 1` and every `CA(N; t, k, q)` (repeated rows
allowed): `q^(2t−3) < 9 (N − q^t)²`, computed in `ℚ`; equivalently `N − q^t > q^(t − 3/2)/3`.
Source: `Can464.K4Rest.K4Corollary`. -/
theorem corollaryB :
  ∀ (t q k N : ℕ), 3 ≤ t → 81 ≤ q → Odd q → q + t - 1 ≤ k →
    ∀ A : Fin N → Fin k → Fin q, IsCoveringArray N t k q A →
      (q : ℚ) ^ (2 * t - 3) < 9 * ((N : ℚ) - (q : ℚ) ^ t) ^ 2 := by
  sorry

end BushExcess
