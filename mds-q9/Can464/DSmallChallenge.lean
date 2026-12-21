/-
Statement file for stage 1 of LEAN-SATZ-D: Theorem D (small odd orders) of
`Justus42/covering-arrays-theory`, `docs/manuskript/r1_manuskript.tex`, Section "Small orders"
(Lemma `lem:triples`, Theorem D), commissioned by `docs/fernziel/AUFTRAG_LEAN_SATZ_D.md`
(07.12.2026), building plan `ziele/can-464/versuche/lean-satz-d-bauplan.md` (PR 72), with the
decisions of Justus of 07.12.2026: `q³ + D(q) ≤ N` instead of `D(q) ≤ N − q³`; arithmetic in `ℕ`
with the ceiling `(a + b − 1) / b`; the supplement with `2 ≤ q`.

Füredi's theorem (Z. Füredi, *A projective plane is an outstanding 2-cover*, Discrete Math. 74
(1989) 321–324) is NOT proved here: it enters as the hypothesis `FurediOutstanding q`. Its
original text was not read in this project stage (building plan, section 1.2).

Form: the claims are stated as propositions (`def … : Prop`), as in `K3CouplingChallenge.lean`;
the build workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only
once a theorem of exactly this type exists without `sorry` (`DSmallChecks.lean`).

Imports: only Mathlib (protocol section 10). The covering-array predicate is restated with the same
text as `Can464.IsCoveringArray` in `Challenge.lean`; the check file shows that it is the same
predicate (`Iff.rfl`).
-/
module

public import Mathlib

/-!
# Theorem D for small odd orders

Conventions:
* Rows are given as a function `A : Fin N → Fin k → Fin q`; two indices may carry the same word, so
  **repeated rows are allowed**; `N` counts indices.
* `L = ⌈q/4⌉` is `tripleL q = (q + 3) / 4` in `ℕ`; `B = C(q+1, 3)`, `Q = q²(q − 1)`.
* `D(q) = min(2q, ⌈Q L / (B − L)⌉)` is `dBound q`, with the ceiling `ceilDiv a b = (a + b − 1) / b`
  in `ℕ` (correct for `b > 0`; here `B > L` for `q ≥ 3`). The check file compares it with the
  rational formula at `q = 3, 5, 7, 25`.
* A block family is an indexed family `B : ι → Finset P` (repetitions allowed unless stated).
-/

@[expose] public section

namespace Can464.DSmall

open Finset

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- `L = ⌈q/4⌉`. -/
def tripleL (q : ℕ) : ℕ := (q + 3) / 4

/-- Ceiling of `a / b` in `ℕ` (for `b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `D(q) = min(2q, ⌈q²(q − 1) L / (C(q+1, 3) − L)⌉)` with `L = ⌈q/4⌉`. -/
def dBound (q : ℕ) : ℕ :=
  min (2 * q) (ceilDiv (q ^ 2 * (q - 1) * tripleL q) ((q + 1).choose 3 - tripleL q))

/-- **Füredi's theorem** in the form used by the proof of Theorem D (building plan, 1.1):
`q² + q + 2` pairwise different blocks of size `q + 1` on `q² + q + 1` points that cover every
pair of distinct points contain `q² + q + 1` blocks covering every such pair exactly once (the
lines of a projective plane of order `q`). Hypothesis only; not proved here. -/
def FurediOutstanding (q : ℕ) : Prop :=
  ∀ (P ι : Type) [Fintype P] [DecidableEq P] [Fintype ι] (B : ι → Finset P),
    Fintype.card P = q ^ 2 + q + 1 → Fintype.card ι = q ^ 2 + q + 2 →
    (∀ b, (B b).card = q + 1) → Function.Injective B →
    (∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) →
    ∃ b₀ : ι, ∀ p p' : P, p ≠ p' → ∃! b : ι, b ≠ b₀ ∧ p ∈ B b ∧ p' ∈ B b

/-- `T(X) = Σ_b C(|B b ∩ X|, 3)`, sum over all block indices (same text as
`Can464.K3Coupling.transversalTriples`). In a projective plane this is the number of collinear
triples of `X`. -/
def transversalTriples {P ι : Type} [Fintype ι] [DecidableEq P] (B : ι → Finset P)
    (X : Finset P) : ℕ :=
  ∑ b : ι, ((B b ∩ X).card).choose 3

/-- **Lemma `triples`** (`lem:triples`). In a family of blocks of size `q + 1` on `q² + q + 1`
points covering every pair of distinct points exactly once (a projective plane of order `q`),
`q ≥ 3` odd, every set `X` of `q + 2` points has `T(X) ≥ ⌈q/4⌉`. -/
def TriplesLemma : Prop :=
  ∀ (P ι : Type) [Fintype P] [DecidableEq P] [Fintype ι] (q : ℕ) (B : ι → Finset P)
    (X : Finset P),
    Odd q → 3 ≤ q → Fintype.card P = q ^ 2 + q + 1 → (∀ b, (B b).card = q + 1) →
    (∀ p p' : P, p ≠ p' → ∃! b, p ∈ B b ∧ p' ∈ B b) → X.card = q + 2 →
      tripleL q ≤ transversalTriples B X

/-- There is a projective plane of order `q` (Mathlib's `Configuration.ProjectivePlane`, finite,
with `order = q`). -/
def HasProjectivePlaneOfOrder (q : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    Finite P ∧ Finite L ∧ Configuration.ProjectivePlane.order P L = q

/-- **Theorem D** with Füredi as hypothesis: for odd `q ≥ 3`, every `CA(N; 3, q + 2, q)` has
`N ≥ q³ + D(q)`. -/
def SatzD : Prop :=
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    FurediOutstanding q → Odd q → 3 ≤ q → IsCoveringArray N 3 (q + 2) q A →
      q ^ 3 + dBound q ≤ N

/-- **Supplement** with Füredi as hypothesis: if there is no projective plane of order `q ≥ 2`,
every `CA(N; 3, q + 2, q)` has `N ≥ q³ + 2q`. -/
def SatzDNoPlane : Prop :=
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    FurediOutstanding q → 2 ≤ q → ¬ HasProjectivePlaneOfOrder q →
      IsCoveringArray N 3 (q + 2) q A → q ^ 3 + 2 * q ≤ N

/-- **Füredi-free version**: for odd `q ≥ 3`, every `CA(N; 3, q + 2, q)` has `N ≥ q³ + q`. -/
def SatzDFree : Prop :=
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    Odd q → 3 ≤ q → IsCoveringArray N 3 (q + 2) q A → q ^ 3 + q ≤ N

end Can464.DSmall
