/-
Statement file for the order `Θ(q^(t−1))` of `CAN(t, t + r, q) − q^t` (row R3 "Ordnung, k = t + r"
of `Justus42/covering-arrays-theory`), commissioned by `docs/fernziel/AUFTRAG_LEAN_R3_ORDNUNG.md`
(06.12.2026).

Sources of the statements:
* (L1) lower bound: `docs/fernziel/R3_DIAGONALE.md`, (D1) symbol cut and (D2) linear B2 at
  `t₀ = 2q − 2`, together with deleting columns (`k = t + r` down to `k = t + 2`).
* (L2) upper bound: `docs/fernziel/R3_RANG_ALLGEMEIN.md`, RA1/RA2, transferred from the own
  definition of `RangBruecke.lean` to the definition of `Challenge.lean`.
* (L3) optional: the explicit rational form of (L2), `R3_RANG_ALLGEMEIN.md`, Pflichtpunkt 2.

Form: the claims are stated as propositions (`def … : Prop`), as in `B3Challenge.lean`; the build
workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only once a
theorem of exactly this type exists without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate is restated with the same
text as `Can464.IsCoveringArray` in `Challenge.lean`; the proof file checks that it is the same
predicate (`Iff.rfl`).
-/
module

public import Mathlib

/-!
# Order of `CAN(t, t + r, q) − q^t`: explicit lower and upper bounds

Conventions:
* Rows are given as a function `A : Fin N → Fin k → Fin q` (definition of `Challenge.lean`). Two
  different indices may carry the same word, so **repeated rows are allowed**; `N` counts indices.
* (L1) is stated in `ℤ`, so `N − q^t` is not truncated at `0`.
* (L2) is stated in `ℕ`, without division, as in `RangBruecke.exists_coveringArray`; with
  `n = t + r`, `D = t + 2r − 1` every factor `s^D − s^j`, `j < n`, satisfies `j < D`, so the
  truncated subtraction of `ℕ` does not cut. Dividing by `s^(D n)` gives
  `N ≤ q^n · (1 − ∏_{h=r}^{D} (1 − s^(−h)))`.
* (L3) is stated in `ℚ`.
-/

@[expose] public section

namespace Can464.R3Order

universe u

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- **(L1) Lower bound.** Let `q ≥ 2`, `r ≥ 2`, `t ≥ 2q − 2`. Every `CA(N; t, t + r, q)`
satisfies, in `ℤ`,

  `(2q² − q + 1) · (N − q^t) ≥ q^t · (q − 1)`. -/
def LowerBound : Prop :=
  ∀ (q r t N : ℕ), 2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →
    ∀ A : Fin N → Fin (t + r) → Fin q, IsCoveringArray N t (t + r) q A →
      (q : ℤ) ^ t * ((q : ℤ) - 1) ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t)

/-- **(L2) Upper bound.** Let `K` be a finite field with `|K| = s`, `q = s + 1`, `t ≥ 0`,
`r ≥ 1`, `n = t + r`, `D = t + 2r − 1`. There are `N` and a `CA(N; t, t + r, q)` with

  `N · s^(D n) + q^n · ∏_{j<n} (s^D − s^j) ≤ q^n · s^(D n)`. -/
def UpperBound : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      N * s ^ ((t + 2 * r - 1) * (t + r))
          + q ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))
        ≤ q ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r))

/-- **(L3) Upper bound, explicit (optional).** Same setting as (L2). There are `N` and a
`CA(N; t, t + r, q)` with, in `ℚ`,

  `N − q^t ≤ q^t · ((1 + 1/s)^r · s/(s − 1) − 1)`. -/
def UpperBoundExplicit : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →
    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧
      (N : ℚ) - (q : ℚ) ^ t ≤
        (q : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1)

end Can464.R3Order
