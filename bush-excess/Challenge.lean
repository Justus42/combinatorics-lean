/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# A quantitative strengthening of Bush's bound for strength-three covering arrays

Statement file (Palomar Challenge) of the project `bush-excess`: one project, one manuscript, one
registry entry. It imports only Mathlib. The proofs are in `Solution.lean` and the folder
`Can464/`, except the proof of `triples_parity_bound`: it is Gardiner's `parity_bound` in
`BushExcess/GardinerParity.lean` (MIT licence), reached through `BushExcess/TriplesParity.lean`,
not in `Can464/`. `comparator.json` names the nine compared theorems.

Manuscript: J. Jeserigk, *A quantitative strengthening of Bush's bound for strength-three covering
arrays*, repository `Justus42/covering-arrays-theory`, `docs/manuskript/r1_manuskript.tex`.
References below name the manuscript's labels.

The theorems come in two parts:

* **Part A** (main result): Lemma 1 (`parity_lemma`, `coupling_bound`), Theorem A
  (`theoremA_finite`, `theoremA_limit`) and Corollary B (`corollaryB`).
* **Part D** (small orders, Section "Small orders", `sec:small`): Lemma 2 in two forms
  (`triples_lemma`, `triples_parity_bound`), Theorem D (`theoremD`) and its supplement
  (`theoremD_no_plane`).

Relation to Gardiner's Lean code (`renidrag/covering`, commit
`5f6e50d699824ff72233d38e6250fb71915a5be6`, file
`lean/CoveringDesigns/ProjectiveLinkBounds/Parity.lean`): Gardiner has already formalized both
forms of Lemma 2, as `parity_bound` (`q² − 1 ≤ (4q − 2) · #collinear triples`) and
`collinear_lower_bound` (`⌈q/4⌉ ≤ #collinear triples`). `triples_lemma` here is an alternative
proof of the statement of `collinear_lower_bound` (through the parity lemma of part A).
`triples_parity_bound` reuses Gardiner's proof of `parity_bound` (copied verbatim) through a
bridge to the block encoding used here. Theorem D and its supplement are the main statements of
part D.

## Background

A covering array `CA(N; t, k, q)` is an `N × k` array over `q` symbols in which, on any `t` columns,
every one of the `q^t` assignments occurs in at least one row. Thus `N ≥ q^t`, with equality exactly
for an orthogonal array of index one. For odd `q`, Bush (1952) showed that an index-one orthogonal
array of strength three has at most `q + 1` columns, so every `CA(N; 3, q + 2, q)` has `N > q³`.
The theorems of part A bound the excess `N − q³` from below by a multiple of `q^{3/2}`.
Theorem D gives an explicit lower bound for `N − q³` for every odd `q ≥ 3`. It combines
Gardiner's triple lemma (Lemma 2) with the counting of Colbourn, Kéri, Rivas Soriano and
Schlage-Puchta (Discrete Appl. Math. 158 (2010), proof of Theorem 8.1) and Füredi's theorem
(Discrete Math. 74 (1989), Theorem 2.1; elementary proof by Sane, JCMCC 9 (1991)).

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
* `L = ⌈q/4⌉` is `tripleL q = (q + 3) / 4`; `D(q)` is `dBound q`, with the ceiling
  `ceilDiv a b = (a + b − 1) / b` in `ℕ` (correct for `b > 0`; here `C(q+1, 3) > L` for `q ≥ 3`).
* Inequalities with a division are multiplied out (`4q` in Lemma 1); bounds on `N − q^t` are
  computed in `ℚ`; the limit statement of Theorem A is stated without roots and without `liminf`.

## Differences from the manuscript's wording

* Lemma 1 is stated in two parts (`parity_lemma`, `coupling_bound`), each multiplied by `4q`.
* Theorem A's finite part is `q³ < 9 (N − q³)²`; the manuscript's `N − q³ > q^{3/2}/3` follows
  since `N ≥ q³` (not formalized separately).
* Theorem A's limit part is the root-free form `theoremA_limit`, not the `liminf` itself.
* Theorem D: `q³ + D(q) ≤ N` instead of `Δ_q ≥ D(q)`, all in `ℕ`.
* The supplement of Theorem D is stated for every `q ≥ 2`, not only for odd `q`.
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
