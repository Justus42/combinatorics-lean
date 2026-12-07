/-
Statement file for K4 (table R1 "Untergrenze", exponent 3/2) of `Justus42/covering-arrays-theory`,
commissioned by `docs/fernziel/AUFTRAG_LEAN_K4.md` (06.12.2026). Source of the mathematics:
`docs/fernziel/R1_EXPONENT_32_CHATGPT.md` §5.1–§5.3 (review `R1_EXPONENT_32_GEGENLESE_CLAUDE.md`),
building on stage A (`K3CouplingChallenge.lean`, coupling (4.1)) and stage B (`K3FinChallenge.lean`).

Form: the claims are stated as propositions (`def … : Prop`), as in `K3FinChallenge.lean`; the
build workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only once a
theorem of exactly this type exists without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate and the notions used
(`agreeCount`, `colCount`, `colExcess`, `tripleExcess`, `rowS`, `pairExcess`, `rowHb`, `hLarge`) are
restated with the same text as in `K3FinChallenge.lean`; the check file shows that they are the same
(`Iff.rfl`, `rfl`).
-/
module

public import Mathlib

/-!
# K4: `9 (N − q³)² > q³` for odd `q ≥ 101`

Conventions as in `K3FinChallenge.lean`: rows `A : Fin N → Fin k → Fin q`, **repeated rows
allowed**, all counts count row indices; pairs and triples of columns are 2- and 3-element subsets.
For a row `r` and a threshold `b`: `S(r) = Σ_i e_i(r_i)` (`rowS`),
`h_b(r) = #{e : δ_e(r) > b}` (`rowHb`), `H_groß(r) = Σ_J (m_J(r) − b)_+` (`hLarge`).

* (M7) (§5.1): `3 H_groß(r) ≤ S(r) h_b(r)` for every row, every `b ≥ 0`.
* K4-fin (§5.3): for odd `q ≥ 101` and every `CA(N; 3, q + 2, q)`: `q³ < 9 (N − q³)²`, i.e.
  `N − q³ > q^{3/2}/3`; stated without roots, `N − q³` computed in `ℚ`.
-/

@[expose] public section

namespace Can464.K4

open Finset

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

section Rows

variable {N k q : ℕ}

/-! Notions of stages A and B, same text as in `K3FinChallenge.lean`. -/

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

/-- `δ_e(r) = n_e(r|_e) − q` for a set `e` of columns (used for pairs `|e| = 2`), in `ℤ`. -/
def pairExcess (A : Fin N → Fin k → Fin q) (e : Finset (Fin k)) (r : Fin N) : ℤ :=
  (agreeCount A e r : ℤ) - (q : ℤ)

/-- `h_b(r) = #{{i, j} : δ_ij(r) > b}`. -/
def rowHb (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℕ :=
  (((univ : Finset (Fin k)).powersetCard 2).filter fun e => b < ((pairExcess A e r : ℤ) : ℚ)).card

/-- `H_groß(r) = Σ_{|J| = 3} (m_J(r) − b)_+`. -/
def hLarge (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℚ :=
  ∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, max (((tripleExcess A J r : ℤ) : ℚ) - b) 0

end Rows

/-- **(M7)** (§5.1): for every `CA(N; 3, q + 2, q)`, every threshold `b ≥ 0` and every row `r`:
`3 H_groß(r) ≤ S(r) h_b(r)`. -/
def RowLargeBound : Prop :=
  ∀ (q N : ℕ),
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ (b : ℚ), 0 ≤ b → ∀ r : Fin N,
        3 * hLarge A b r ≤ ((rowS A r : ℤ) : ℚ) * (rowHb A b r : ℚ)

/-- **K4-fin** (§5.3): for every odd `q ≥ 101` and every `CA(N; 3, q + 2, q)` (repeated rows
allowed): `q³ < 9 (N − q³)²`. -/
def K4FinBound : Prop :=
  ∀ (q N : ℕ), 101 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      (q : ℚ) ^ 3 < 9 * ((N : ℚ) - (q : ℚ) ^ 3) ^ 2

end Can464.K4
