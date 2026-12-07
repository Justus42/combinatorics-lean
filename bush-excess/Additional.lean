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
# Additional theorems: formalized in this repository, but not included in the registered claim set

The three theorems below are proved here and pass the same checks as the registered theorems
(`Checks.lean` prints their axioms; CI admits only `propext`, `Classical.choice`, `Quot.sound`).
They are formalized in this repository, but not included in the registered claim set: Palomar's
comparator does not compare them, and neither `comparator.json` nor `Challenge.lean` names them.
They are known results or consequences of known arguments:

* `triples_lemma`: Lemma 2 (Gardiner), `T(X) ≥ ⌈q/4⌉`. An alternative Lean proof (through the
  parity lemma) of a statement Gardiner has already formalized as `collinear_lower_bound`
  (`renidrag/covering`, commit `5f6e50d699824ff72233d38e6250fb71915a5be6`,
  `lean/CoveringDesigns/ProjectiveLinkBounds/Parity.lean`).
* `triples_parity_bound`: Lemma 2 (Gardiner) in its strengthened form `q² − 1 ≤ (4q − 2) T(X)`.
  The proof is Gardiner's own Lean proof `parity_bound` (same file and commit), copied verbatim
  under the MIT licence into `BushExcess/GardinerParity.lean` and reached through
  `BushExcess/TriplesParity.lean`.
* `theoremD_no_plane`: the supplement of Theorem D, `N ≥ q³ + 2q` when no projective plane of
  order `q` exists; a consequence of the intersection argument in the proof of Theorem 8.1 of
  Colbourn–Kéri–Rivas Soriano–Schlage-Puchta with Füredi's theorem, the latter through
  Gardiner's Lean formalization of Sane's argument.

The statements use the definitions of `BushExcess/Defs.lean`. `tools/compare_statements.py`
compares `triples_lemma` and `theoremD_no_plane` with their source propositions in `Can464/`.

## Differences from the manuscript's wording

* Lemma 2 is formalized in Gardiner's strengthened form q² − 1 ≤ (4q − 2)T(X) and the bound
  T(X) ≥ ⌈q/4⌉; the inequality o ≤ 4T(X), used only in the prose remark on q = 7, is not
  formalized.
* The supplement of Theorem D is stated for every `q ≥ 2`, not only for odd `q`.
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
