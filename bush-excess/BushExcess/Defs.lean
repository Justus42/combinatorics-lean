/-
Definitions used by the statement files `ChallengeA.lean` and `ChallengeD.lean`, each stated once.

Every definition below is copied word for word into the statement file that uses it
(`tools/compare_statements.py` checks this in CI). The solution modules `SolutionA.lean` and
`SolutionD.lean` import this module, so that Palomar's comparator finds the same constants, with
the same bodies, on both sides.

The bodies are the ones of the source project `Justus42/open-conjecture-targets`,
`ziele/can-464/lean/Can464/K3CouplingChallenge.lean` (covering arrays, rows, blocks) and
`DSmallChallenge.lean` (`tripleL`, `ceilDiv`, `dBound`, `HasProjectivePlaneOfOrder`). There,
`IsCoveringArray` is stated three times and `transversalTriples` twice, with the same text; here
each is stated once (`transversalTriples` in the universe-polymorphic form of
`K3CouplingChallenge.lean`).
-/
module

public import Mathlib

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

end BushExcess
