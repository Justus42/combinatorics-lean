/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import BushExcess.Defs
public import Can464.DSmallTriples
public import Can464.DSmallFurediSaneBridge
public import BushExcess.TriplesParity

/-!
# Solution for entry D

Each theorem below has exactly the statement of the theorem of the same name in
`ChallengeD.lean`, built on the definitions of `BushExcess/Defs.lean` (word for word the
definitions of `ChallengeD.lean`). The proofs of `triples_lemma`, `theoremD` and
`theoremD_no_plane` are the corresponding theorems of the proof library `Can464/`, copied from
`Justus42/open-conjecture-targets` (see `README.md`); the definitions there have the same bodies,
so the types agree by unfolding. The proof of `triples_parity_bound` is
`BushExcess/TriplesParity.lean`, a bridge to Gardiner's `parity_bound`
(`BushExcess/GardinerParity.lean`, MIT licence).
-/

@[expose] public section

namespace BushExcess

open Finset

universe u v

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
