/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Strength-three covering arrays beyond Bush's bound: Lemma 2 (Gardiner) and Theorem D

Statement file (Palomar Challenge) of entry D of the project `bush-excess`. It imports only
Mathlib. The proofs are in `SolutionD.lean` and the folder `Can464/`, except the proof of
`triples_parity_bound`: it is Gardiner's `parity_bound` in `BushExcess/GardinerParity.lean` (MIT
licence), reached through `BushExcess/TriplesParity.lean`, not in `Can464/`. `comparator-d.json`
names the four compared theorems.

Relation to Gardiner's Lean code (`renidrag/covering`, commit
`5f6e50d699824ff72233d38e6250fb71915a5be6`, file
`lean/CoveringDesigns/ProjectiveLinkBounds/Parity.lean`): Gardiner has already formalized both
forms of Lemma 2, as `parity_bound` (`q² − 1 ≤ (4q − 2) · #collinear triples`) and
`collinear_lower_bound` (`⌈q/4⌉ ≤ #collinear triples`). `triples_lemma` here is an alternative
proof of the statement of `collinear_lower_bound` (through the parity lemma of entry A).
`triples_parity_bound` reuses Gardiner's proof of `parity_bound` (copied verbatim) through a
bridge to the block encoding used here. Theorem D and its supplement are the main statements of
this entry.

Manuscript: J. Jeserigk, *A quantitative strengthening of Bush's bound for strength-three covering
arrays*, repository `Justus42/covering-arrays-theory`, `docs/manuskript/r1_manuskript.tex`,
Section "Small orders" (`sec:small`).

## Background

A covering array `CA(N; t, k, q)` is an `N × k` array over `q` symbols in which, on any `t` columns,
every one of the `q^t` assignments occurs in at least one row. For odd `q`, Bush (1952) showed that
every `CA(N; 3, q + 2, q)` has `N > q³`. Theorem D gives an explicit lower bound for `N − q³` for
every odd `q ≥ 3`. It combines Gardiner's triple lemma (Lemma 2) with the counting of
Colbourn, Kéri, Rivas Soriano and Schlage-Puchta (Discrete Appl. Math. 158 (2010), proof of
Theorem 8.1) and Füredi's theorem (Discrete Math. 74 (1989), Theorem 2.1; elementary proof by
Sane, JCMCC 9 (1991)).

## Conventions

* Rows are given as a function `A : Fin N → Fin k → Fin q`. Two different indices may carry the
  same word, so **repeated rows are allowed**; `N` counts indices.
* A block family is an indexed family `B : ι → Finset P`; `T(X) = Σ_b C(|B_b ∩ X|, 3)`
  (`transversalTriples`).
* `L = ⌈q/4⌉` is `tripleL q = (q + 3) / 4`; `D(q)` is `dBound q`, with the ceiling
  `ceilDiv a b = (a + b − 1) / b` in `ℕ` (correct for `b > 0`; here `C(q+1, 3) > L` for `q ≥ 3`).

## Differences from the manuscript's wording

* `q³ + D(q) ≤ N` instead of `Δ_q ≥ D(q)`, all in `ℕ`.
* The supplement is stated for every `q ≥ 2`, not only for odd `q`.
* The remark "in particular `Δ_q ≥ (3q − 1)/2`" of Theorem D is not stated here.
* Lemma 2 is formalized in Gardiner's strengthened form q² − 1 ≤ (4q − 2)T(X) and the bound
  T(X) ≥ ⌈q/4⌉; the inequality o ≤ 4T(X), used only in the prose remark on q = 7, is not
  formalized.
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

section Blocks

variable {P : Type u} {ι : Type v} [Fintype ι] [DecidableEq P]

/-- `T = Σ_b C(|B b ∩ X|, 3)`, sum over all block indices `b`. In a projective plane this is the
number of collinear triples of `X`. -/
def transversalTriples (B : ι → Finset P) (X : Finset P) : ℕ :=
  ∑ b : ι, ((B b ∩ X).card).choose 3

end Blocks

/-- `L = ⌈q/4⌉`. -/
def tripleL (q : ℕ) : ℕ := (q + 3) / 4

/-- Ceiling of `a / b` in `ℕ` (for `b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `D(q) = min(2q, ⌈q²(q − 1) L / (C(q+1, 3) − L)⌉)` with `L = ⌈q/4⌉`. -/
def dBound (q : ℕ) : ℕ :=
  min (2 * q) (ceilDiv (q ^ 2 * (q - 1) * tripleL q) ((q + 1).choose 3 - tripleL q))

/-- There is a projective plane of order `q` (Mathlib's `Configuration.ProjectivePlane`, finite,
with `order = q`). -/
def HasProjectivePlaneOfOrder (q : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    Finite P ∧ Finite L ∧ Configuration.ProjectivePlane.order P L = q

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
      tripleL q ≤ transversalTriples B X := by
  sorry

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
      q ^ 2 - 1 ≤ (4 * q - 2) * transversalTriples B X := by
  sorry

/-- **Theorem D** (manuscript: Theorem D, inequality `eq:D`, Section "Small orders"): for odd
`q ≥ 3`, every `CA(N; 3, q + 2, q)` (repeated rows allowed) has `N ≥ q³ + D(q)` with
`D(q) = min(2q, ⌈q²(q − 1) L / (C(q+1, 3) − L)⌉)`, `L = ⌈q/4⌉`. No hypothesis: Füredi's theorem
is proved in the solution (through Gardiner's Lean formalization of Sane's proof).
Source: `Can464.DSmall.SatzDUnconditional`. -/
theorem theoremD :
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    Odd q → 3 ≤ q → IsCoveringArray N 3 (q + 2) q A → q ^ 3 + dBound q ≤ N := by
  sorry

/-- **Theorem D, supplement** (manuscript: Theorem D, last sentence): if there is no projective
plane of order `q ≥ 2`, every `CA(N; 3, q + 2, q)` (repeated rows allowed) has `N ≥ q³ + 2q`.
The manuscript states it for odd `q ≥ 3`; here `q ≥ 2` suffices.
Source: `Can464.DSmall.SatzDNoPlaneUnconditional`. -/
theorem theoremD_no_plane :
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    2 ≤ q → ¬ HasProjectivePlaneOfOrder q → IsCoveringArray N 3 (q + 2) q A →
      q ^ 3 + 2 * q ≤ N := by
  sorry

end BushExcess
