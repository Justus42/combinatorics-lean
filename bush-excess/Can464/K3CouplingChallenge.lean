/-
Statement file for stage A of the formalisation of K3 (table R1 "Untergrenze, superlinear" of
`Justus42/covering-arrays-theory`), commissioned by `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_A.md`
(06.12.2026), version (a) of `docs/fernziel/K3_LEAN_MACHBARKEIT.md` §1.

Source of the mathematics: `docs/fernziel/R1_KOPPLUNG_SUPERLINEAR.md` §2 (notation, (2.4)),
§3 (parity lemma), §4 (coupling inequality (4.1)), with the review `R1_GEGENLESE_K_CLAUDE.md`.

Form: the claims are stated as propositions (`def … : Prop`), as in `B3Challenge.lean`,
`R3OrderChallenge.lean` and `RankLabelChallenge.lean`; the build workflow fails on every `sorry`
outside `Challenge.lean`. A claim counts as proved only once a theorem of exactly this type exists
without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate is restated with the same
text as `Can464.IsCoveringArray` in `Challenge.lean`; the check file shows that it is the same
predicate (`Iff.rfl`).
-/
module

public import Mathlib

/-!
# Coupling inequality (4.1) and the abstract parity lemma

Conventions, following §2 of the source:
* Rows are given as a function `A : Fin N → Fin k → Fin q` (definition of `Challenge.lean`). Two
  different indices may carry the same word, so **repeated rows are allowed**; `N` counts indices,
  and all counts below count row indices.
* Columns are `Fin k`, symbols `Fin q` (the alphabet `V`, `|V| = q`).
* `n_J(r|_J)`, for a set `J` of columns and a row `r`, is the number of row indices `s` that agree
  with `r` on every column of `J` (`agreeCount`). For `J = {i}` this is `n_i(r_i)`.
* `e_i(a) = n_i(a) − q²` (`colExcess`), `m_J(r) = n_J(r|_J) − 1` (`tripleExcess`), both in `ℤ`.
* `S(r) = Σ_i e_i(r_i)` (`rowS`), `H(r) = Σ_{|J| = 3} m_J(r)` (`rowH`), `a(r, s)` the number of
  columns where rows `r` and `s` agree (`agreements`).
* (4.1) reads `H(r) ≥ A_q − S(r)/2` with `A_q = (q − 1)(q² − 1)/(4q)`. Since `q > 0` it is stated
  multiplied by `4q`, without a division: `4q · H(r) + 2q · S(r) ≥ (q − 1)(q² − 1)`, in `ℤ`.
* The parity lemma (§3.1–§3.4) is stated for an abstract indexed family of blocks (repetitions
  allowed): `ρ(x)` is the number of block indices containing `x` (`blockDegree`),
  `T = Σ_b C(|B_b ∩ X|, 3)` (`transversalTriples`, = `Σ_h C(h, 3) a_h` of §3.2) and
  `D = Σ_{x ∈ X} (ρ(x) − (q + 1))` (`transversalExcess`, = `Σ_{x ∈ X} η(x)` of §3.1–§3.2).
  Its conclusion `T ≥ (q² − 1)/(4q) − D/2` ((P) of §3.4) is stated multiplied by `4q`.
-/

@[expose] public section

namespace Can464.K3Coupling

open Finset

universe u v

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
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

/-- `a(r, s)`: the number of columns `i` with `A r i = A s i`. -/
def agreements (A : Fin N → Fin k → Fin q) (r s : Fin N) : ℕ :=
  (univ.filter fun i => A r i = A s i).card

end Rows

section Blocks

variable {P : Type u} {ι : Type v} [Fintype ι] [DecidableEq P]

/-- `ρ(x)`: the number of block indices `b` with `x ∈ B b`. -/
def blockDegree (B : ι → Finset P) (x : P) : ℕ :=
  (univ.filter fun b => x ∈ B b).card

/-- `T = Σ_b C(|B b ∩ X|, 3)`, sum over all block indices `b`. -/
def transversalTriples (B : ι → Finset P) (X : Finset P) : ℕ :=
  ∑ b : ι, ((B b ∩ X).card).choose 3

/-- `D = Σ_{x ∈ X} (ρ(x) − (q + 1))` (in `ℤ`). -/
def transversalExcess (q : ℕ) (B : ι → Finset P) (X : Finset P) : ℤ :=
  ∑ x ∈ X, ((blockDegree B x : ℤ) - ((q : ℤ) + 1))

end Blocks

/-- **(2.4), second form of `H`.** For every array and every row index `r`,
`H(r) = Σ_{s ≠ r} C(a(r, s), 3)`, sum over all row indices `s ≠ r`. -/
def RowTripleIdentity : Prop :=
  ∀ (N k q : ℕ) (A : Fin N → Fin k → Fin q) (r : Fin N),
    rowH A r = ∑ s ∈ (univ : Finset (Fin N)).erase r, (((agreements A r s).choose 3 : ℕ) : ℤ)

/-- **Abstract parity lemma** (§3.1–§3.4, (P) multiplied by `4q`). Let `q` be odd. Let `B` be an
indexed family of blocks (repetitions allowed) of size `q + 1` on a set of `q² + q + 1` points such
that every pair of distinct points lies in at least one block, and let `X` be a set of `q + 2`
points. Then `4q · T + 2q · D ≥ q² − 1`. -/
def ParityLemma : Prop :=
  ∀ (P : Type u) (ι : Type v) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ)
    (B : ι → Finset P) (X : Finset P),
    Odd q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      (q : ℤ) ^ 2 - 1
        ≤ 4 * (q : ℤ) * (transversalTriples B X : ℤ) + 2 * (q : ℤ) * transversalExcess q B X

/-- **Coupling inequality (4.1)**, multiplied by `4q`. Let `q ≥ 3` be odd. For every
`CA(N; 3, q + 2, q)` (repeated rows allowed) and every row index `r`:
`4q · H(r) + 2q · S(r) ≥ (q − 1)(q² − 1)`. -/
def CouplingBound : Prop :=
  ∀ (q N : ℕ), 3 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ r : Fin N,
        ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) ≤ 4 * (q : ℤ) * rowH A r + 2 * (q : ℤ) * rowS A r

end Can464.K3Coupling
