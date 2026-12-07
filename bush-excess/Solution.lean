/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import BushExcess.Defs
public import Can464.K3CouplingParity
public import Can464.K3CouplingChain
public import Can464.K4RestChain
public import Can464.K4RestCorollary
public import Can464.K4RestLimit
public import Can464.DSmallTriples
public import Can464.DSmallFurediSaneBridge
public import BushExcess.TriplesParity

/-!
# Solution

Each theorem below has exactly the statement of the theorem of the same name in
`Challenge.lean`, built on the definitions of `BushExcess/Defs.lean` (word for word the
definitions of `Challenge.lean`). The proofs of all theorems except `triples_parity_bound` are
the corresponding theorems of the proof library `Can464/`, copied from
`Justus42/open-conjecture-targets` (see `README.md`); the definitions there have the same bodies,
so the types agree by unfolding. The proof of `triples_parity_bound` is
`BushExcess/TriplesParity.lean`, a bridge to Gardiner's `parity_bound`
(`BushExcess/GardinerParity.lean`, MIT licence).
-/

@[expose] public section

namespace BushExcess

open Finset

universe u v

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
        ≤ 4 * (q : ℤ) * (transversalTriples B X : ℤ) + 2 * (q : ℤ) * transversalExcess q B X :=
  Can464.K3Coupling.parityLemma

/-- **Lemma 1 (Parity and coupling), coupling inequality** (manuscript: Lemma "Parity and
coupling", `lem:parity`, inequality for `H(r)`), multiplied by `4q`. Let `q ≥ 3` be odd. For every
`CA(N; 3, q + 2, q)` (repeated rows allowed) and every row index `r`:
`4q · H(r) + 2q · S(r) ≥ (q − 1)(q² − 1)`, i.e. `H(r) ≥ (q − 1)(q² − 1)/(4q) − S(r)/2`.
Source: `Can464.K3Coupling.CouplingBound`. -/
theorem coupling_bound :
  ∀ (q N : ℕ), 3 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ r : Fin N,
        ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) ≤ 4 * (q : ℤ) * rowH A r + 2 * (q : ℤ) * rowS A r :=
  Can464.K3Coupling.couplingBound

/-- **Theorem A, finite part** (manuscript: Theorem A, Section "Proof of Theorem A",
`sec:r1-k4`): for every odd `q ≥ 81` and every `CA(N; 3, q + 2, q)` (repeated rows allowed):
`q³ < 9 (N − q³)²`, computed in `ℚ`. Since `N ≥ q³`, this is `N − q³ > q^{3/2}/3`.
Source: `Can464.K4Rest.K4FinBound81`. -/
theorem theoremA_finite :
  ∀ (q N : ℕ), 81 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      (q : ℚ) ^ 3 < 9 * ((N : ℚ) - (q : ℚ) ^ 3) ^ 2 :=
  Can464.K4Rest.k4FinBound81

/-- **Theorem A, limit part, root-free** (manuscript: Theorem A, inequality `eq:limit`,
`liminf_{q odd} Δ_q / q^{3/2} ≥ c_* = [(2000/729)^{1/4} + √(5/3)]^{−1}`). Stated without roots
and without `liminf`: for rational `x, α, γ > 0` with `(2000/729) x⁴ < α⁴`, `(5/3) x² < γ²` and
`α + γ < 1` there is `q₀` such that for every odd `q ≥ q₀` and every `CA(N; 3, q + 2, q)`
(repeated rows allowed): `x² q³ < (N − q³)²`. Every rational `x < c_*` admits such `α, γ`, so this
is equivalent to `eq:limit` (the equivalence itself is not formalized).
Source: `Can464.K4Rest.K4LimitBound`. -/
theorem theoremA_limit :
  ∀ x : ℚ, 0 < x → ∀ α γ : ℚ, 0 < α → 0 < γ →
    2000 / 729 * x ^ 4 < α ^ 4 → 5 / 3 * x ^ 2 < γ ^ 2 → α + γ < 1 →
      ∃ q₀ : ℕ, ∀ (q N : ℕ), q₀ ≤ q → Odd q →
        ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
          x ^ 2 * (q : ℚ) ^ 3 < ((N : ℚ) - (q : ℚ) ^ 3) ^ 2 :=
  Can464.K4Rest.k4LimitBound

/-- **Corollary B** (manuscript: Corollary B, Section "Higher strength", `sec:higher`): for every
`t ≥ 3`, every odd `q ≥ 81`, every `k ≥ q + t − 1` and every `CA(N; t, k, q)` (repeated rows
allowed): `q^(2t−3) < 9 (N − q^t)²`, computed in `ℚ`; equivalently `N − q^t > q^(t − 3/2)/3`.
Source: `Can464.K4Rest.K4Corollary`. -/
theorem corollaryB :
  ∀ (t q k N : ℕ), 3 ≤ t → 81 ≤ q → Odd q → q + t - 1 ≤ k →
    ∀ A : Fin N → Fin k → Fin q, IsCoveringArray N t k q A →
      (q : ℚ) ^ (2 * t - 3) < 9 * ((N : ℚ) - (q : ℚ) ^ t) ^ 2 :=
  Can464.K4Rest.k4Corollary

/-- **Lemma 2 (Gardiner)** (manuscript: Lemma "Gardiner", `lem:triples`, Section "Small orders").
In a family of blocks of size `q + 1` on `q² + q + 1` points covering every pair of distinct
points exactly once (a projective plane of order `q`), `q ≥ 3` odd, every set `X` of `q + 2`
points has at least `⌈q/4⌉` collinear triples: `T(X) ≥ ⌈q/4⌉`.
Source: `Can464.DSmall.TriplesLemma`. -/
theorem triples_lemma :
  ∀ (P ι : Type) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ) (B : ι → Finset P)
    (X : Finset P),
    Odd q → 3 ≤ q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      tripleL q ≤ transversalTriples B X :=
  Can464.DSmall.triplesLemma

/-- **Lemma 2 (Gardiner), strengthened form** (manuscript: Lemma "Gardiner", `lem:triples`, inequality
`q² − 1 ≤ (4q − 2) T(X)`). In a family of blocks of size `q + 1` on `q² + q + 1` points covering
every pair of distinct points exactly once (a projective plane of order `q`), `q ≥ 3` odd, every
set `X` of `q + 2` points satisfies `q² − 1 ≤ (4q − 2) · T(X)`. Subtraction in `ℕ`; both
differences are positive for `q ≥ 3`. Proof: Gardiner's `parity_bound` (MIT licence, copied in
`BushExcess/GardinerParity.lean`). No source proposition in `can-464`. -/
theorem triples_parity_bound :
  ∀ (P ι : Type) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ) (B : ι → Finset P)
    (X : Finset P),
    Odd q → 3 ≤ q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      q ^ 2 - 1 ≤ (4 * q - 2) * transversalTriples B X :=
  TriplesParity.triplesParityBound

/-- **Theorem D** (manuscript: Theorem D, inequality `eq:D`, Section "Small orders"): for odd
`q ≥ 3`, every `CA(N; 3, q + 2, q)` (repeated rows allowed) has `N ≥ q³ + D(q)` with
`D(q) = min(2q, ⌈q²(q − 1) L / (C(q+1, 3) − L)⌉)`, `L = ⌈q/4⌉`. No hypothesis: Füredi's theorem
is proved in the solution (through Gardiner's Lean formalization of Sane's proof).
Source: `Can464.DSmall.SatzDUnconditional`. -/
theorem theoremD :
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    Odd q → 3 ≤ q → IsCoveringArray N 3 (q + 2) q A → q ^ 3 + dBound q ≤ N :=
  Can464.DSmall.satzDUnconditional

/-- **Theorem D, supplement** (manuscript: Theorem D, last sentence): if there is no projective
plane of order `q ≥ 2`, every `CA(N; 3, q + 2, q)` (repeated rows allowed) has `N ≥ q³ + 2q`.
The manuscript states it for odd `q ≥ 3`; here `q ≥ 2` suffices.
Source: `Can464.DSmall.SatzDNoPlaneUnconditional`. -/
theorem theoremD_no_plane :
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    2 ≤ q → ¬ HasProjectivePlaneOfOrder q → IsCoveringArray N 3 (q + 2) q A →
      q ^ 3 + 2 * q ≤ N :=
  Can464.DSmall.satzDNoPlaneUnconditional

end BushExcess
