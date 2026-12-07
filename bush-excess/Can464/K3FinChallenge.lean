/-
Statement file for stage B of the formalisation of K3 (table R1 "Untergrenze, superlinear" of
`Justus42/covering-arrays-theory`), commissioned by `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_B.md`
(06.12.2026): Glieder 7–10 of `docs/fernziel/K3_LEAN_MACHBARKEIT.md`, version (b) of its §1.

Source of the mathematics: `docs/fernziel/R1_KOPPLUNG_SUPERLINEAR.md` §2 ((2.3), (2.5)), §6.1 ((W),
(6.1)), §7 ((7.1)–(7.3), K3-fin), building on stage A (`K3CouplingChallenge.lean`).

Form: the claims are stated as propositions (`def … : Prop`), as in `K3CouplingChallenge.lean`; the
build workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only once a
theorem of exactly this type exists without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate and the notions of stage A
(`agreeCount`, `colCount`, `colExcess`, `tripleExcess`, `rowS`, `rowH`) are restated with the same
text as in `K3CouplingChallenge.lean`; the check file shows that they are the same (`Iff.rfl`, `rfl`).
-/
module

public import Mathlib

/-!
# K3-fin: the finite, polynomial form of K3

Conventions, following §2, §6.1 and §7 of the source:
* Rows are given as a function `A : Fin N → Fin k → Fin q`, **repeated rows allowed**; all counts
  count row indices. In the statements about arrays `k = q + 2`.
* Unordered pairs and triples of columns are 2- and 3-element subsets of `Fin k`
  (`powersetCard 2`, `powersetCard 3`); `Σ_{i<j}` of the source is the sum over 2-element subsets.
* `δ_e(r) = n_e(r|_e) − q` for a pair `e` (`pairExcess`, in `ℤ`), `m_J(r)` as in stage A.
* `R(r) = #{J : |J| = 3, m_J(r) > 0}` (`rowR`).
* For a threshold `b` (rational): `P_b(r) = Σ_e min(δ_e(r), b)` (`rowPb`),
  `h_b(r) = #{e : δ_e(r) > b}` (`rowHb`), `H_klein(r) = Σ_J min(m_J(r), b)` (`hSmall`),
  `H_groß(r) = Σ_J (m_J(r) − b)_+` (`hLarge`), all in `ℚ` except `h_b` and `R` in `ℕ`.
* `d = N − q³` (`excessD`, in `ℚ`), `A_q = (q − 1)(q² − 1)/(4q)` (`aQ`), and with `k = q + 2`:
  `B_S = k d (q² + d)/N`, `B_R = 2 C(k, 3) d/N`, `B_b = (q + b) C(k, 2) d/N`,
  `C_b = (1 + q/b) C(k, 2) d/N` (`budgetS`, `budgetR`, `budgetB`, `budgetC`).
* Roots are removed by raising to a power: (W) `Σ u ≤ c₀ P R^{1/3}` with `c₀³ = 8/36` becomes
  `36 (Σ u)³ ≤ 8 P³ R`; (6.1) `t ≤ (2h)^{3/2}/6` becomes `36 t² ≤ 8 h³`; (7.1) is (W) for a row;
  (7.2) `H_groß ≤ (d/6)(2h_b)^{3/2}` becomes `36 H_groß² ≤ 8 d² h_b³`.
* The budgets (2.5), (7.3) `mean ≤ B` are stated as `Σ_r ≤ N · B`.
* K3-fin (version (b) of the feasibility file): the term `c₀ B_b B_R^{1/3} ε^{−4/3}` of `L` is
  replaced by any `Y ≥ 0` with `9 ε⁴ Y³ ≥ 2 B_b³ B_R` (that is `Y ≥ c₀ B_b B_R^{1/3} ε^{−4/3}`), and
  the conclusion `C_b ≥ ((1 − 3ε)/2)(6L/d)^{2/3}` for `L > 0` is cubed: `2 d² C_b³ ≥ 9 (1 − 3ε)³ L²`.
-/

@[expose] public section

namespace Can464.K3Fin

open Finset

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

section Rows

variable {N k q : ℕ}

/-! Notions of stage A, same text as in `K3CouplingChallenge.lean`. -/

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

/-! Notions of stage B. -/

/-- `δ_e(r) = n_e(r|_e) − q` for a set `e` of columns (used for pairs `|e| = 2`), in `ℤ`. -/
def pairExcess (A : Fin N → Fin k → Fin q) (e : Finset (Fin k)) (r : Fin N) : ℤ :=
  (agreeCount A e r : ℤ) - (q : ℤ)

/-- `R(r) = #{J : |J| = 3, m_J(r) > 0}`. -/
def rowR (A : Fin N → Fin k → Fin q) (r : Fin N) : ℕ :=
  (((univ : Finset (Fin k)).powersetCard 3).filter fun J => 0 < tripleExcess A J r).card

/-- `P_b(r) = Σ_{i<j} min(δ_ij(r), b)`, sum over all pairs of columns. -/
def rowPb (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℚ :=
  ∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, min ((pairExcess A e r : ℤ) : ℚ) b

/-- `h_b(r) = #{{i, j} : δ_ij(r) > b}`. -/
def rowHb (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℕ :=
  (((univ : Finset (Fin k)).powersetCard 2).filter fun e => b < ((pairExcess A e r : ℤ) : ℚ)).card

/-- `H_klein(r) = Σ_{|J| = 3} min(m_J(r), b)`. -/
def hSmall (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℚ :=
  ∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, min ((tripleExcess A J r : ℤ) : ℚ) b

/-- `H_groß(r) = Σ_{|J| = 3} (m_J(r) − b)_+`. -/
def hLarge (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N) : ℚ :=
  ∑ J ∈ (univ : Finset (Fin k)).powersetCard 3, max (((tripleExcess A J r : ℤ) : ℚ) - b) 0

end Rows

/-! Numbers of §2.1, §4 and §7.2 (with `k = q + 2`). -/

/-- `d = N − q³`. -/
def excessD (q N : ℕ) : ℚ := (N : ℚ) - (q : ℚ) ^ 3

/-- `A_q = (q − 1)(q² − 1)/(4q)`. -/
def aQ (q : ℕ) : ℚ := ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) / (4 * (q : ℚ))

/-- `B_S = k d (q² + d)/N`. -/
def budgetS (q N : ℕ) : ℚ :=
  ((q : ℚ) + 2) * excessD q N * ((q : ℚ) ^ 2 + excessD q N) / (N : ℚ)

/-- `B_R = 2 C(k, 3) d/N`. -/
def budgetR (q N : ℕ) : ℚ :=
  2 * (((q + 2).choose 3 : ℕ) : ℚ) * excessD q N / (N : ℚ)

/-- `B_b = (q + b) C(k, 2) d/N`. -/
def budgetB (q N : ℕ) (b : ℚ) : ℚ :=
  ((q : ℚ) + b) * (((q + 2).choose 2 : ℕ) : ℚ) * excessD q N / (N : ℚ)

/-- `C_b = (1 + q/b) C(k, 2) d/N`. -/
def budgetC (q N : ℕ) (b : ℚ) : ℚ :=
  (1 + (q : ℚ) / b) * (((q + 2).choose 2 : ℕ) : ℚ) * excessD q N / (N : ℚ)

/-- `L = A_q − B_S/(2ε) − Y` (version (b): `Y` in place of `c₀ B_b B_R^{1/3} ε^{−4/3}`). -/
def marginL (q N : ℕ) (ε Y : ℚ) : ℚ := aQ q - budgetS q N / (2 * ε) - Y

/-- **(W), weighted triangle lemma** (§6.1), cubed. Let `w ≥ 0` be weights on the edges (2-element
subsets) of `Fin k`, `P_w = Σ_e w_e`, `𝒯` a set of `R` distinct triangles (3-element subsets) and
`0 ≤ u_J ≤ min_{e ⊆ J} w_e` for `J ∈ 𝒯`. Then `36 (Σ_{J ∈ 𝒯} u_J)³ ≤ 8 P_w³ R`. -/
def WeightedTriangle : Prop :=
  ∀ (k : ℕ) (w : Finset (Fin k) → ℚ) (T : Finset (Finset (Fin k))) (u : Finset (Fin k) → ℚ),
    (∀ e ∈ (univ : Finset (Fin k)).powersetCard 2, 0 ≤ w e) →
    T ⊆ (univ : Finset (Fin k)).powersetCard 3 →
    (∀ J ∈ T, 0 ≤ u J) →
    (∀ J ∈ T, ∀ e ∈ J.powersetCard 2, u J ≤ w e) →
      36 * (∑ J ∈ T, u J) ^ 3
        ≤ 8 * (∑ e ∈ (univ : Finset (Fin k)).powersetCard 2, w e) ^ 3 * (T.card : ℚ)

/-- **(6.1), triangle count**, squared. A graph on `Fin k` with edge set `E` (2-element subsets),
`h = |E|` edges and `t` triangles (3-element subsets all of whose pairs are edges) has
`36 t² ≤ 8 h³`. -/
def TriangleCount : Prop :=
  ∀ (k : ℕ) (E : Finset (Finset (Fin k))), E ⊆ (univ : Finset (Fin k)).powersetCard 2 →
    36 * ((((univ : Finset (Fin k)).powersetCard 3).filter fun J => J.powersetCard 2 ⊆ E).card) ^ 2
      ≤ 8 * E.card ^ 3

/-- **(7.1)**, cubed. For every `CA(N; 3, q + 2, q)`, `q ≥ 1`, every `b ≥ 0` and every row `r`:
`36 H_klein(r)³ ≤ 8 P_b(r)³ R(r)`. -/
def SmallBound : Prop :=
  ∀ (q N : ℕ), 1 ≤ q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ (b : ℚ), 0 ≤ b → ∀ r : Fin N,
        36 * hSmall A b r ^ 3 ≤ 8 * rowPb A b r ^ 3 * (rowR A r : ℚ)

/-- **(7.2)**, squared. For every `CA(N; 3, q + 2, q)`, `q ≥ 1`, every `b ≥ 0` and every row `r`:
`36 H_groß(r)² ≤ 8 d² h_b(r)³`, `d = N − q³`. -/
def LargeBound : Prop :=
  ∀ (q N : ℕ), 1 ≤ q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ (b : ℚ), 0 ≤ b → ∀ r : Fin N,
        36 * hLarge A b r ^ 2 ≤ 8 * excessD q N ^ 2 * (rowHb A b r : ℚ) ^ 3

/-- **Decomposition** (§7.1): `H(r) = H_klein(r) + H_groß(r)` for every array, every `b`, every row. -/
def SplitIdentity : Prop :=
  ∀ (N k q : ℕ) (A : Fin N → Fin k → Fin q) (b : ℚ) (r : Fin N),
    ((rowH A r : ℤ) : ℚ) = hSmall A b r + hLarge A b r

/-- **Budgets (2.5) and (7.3)**, as sums over the row indices. For every `CA(N; 3, q + 2, q)`,
`q ≥ 1`, and every `b > 0`: `Σ_r S(r) ≤ N B_S`, `Σ_r R(r) ≤ N B_R`, `Σ_r P_b(r) ≤ N B_b`,
`Σ_r h_b(r) ≤ N C_b`. -/
def Budgets : Prop :=
  ∀ (q N : ℕ), 1 ≤ q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ (b : ℚ), 0 < b →
        (∑ r, ((rowS A r : ℤ) : ℚ) ≤ (N : ℚ) * budgetS q N) ∧
        (∑ r, (rowR A r : ℚ) ≤ (N : ℚ) * budgetR q N) ∧
        (∑ r, rowPb A b r ≤ (N : ℚ) * budgetB q N b) ∧
        (∑ r, (rowHb A b r : ℚ) ≤ (N : ℚ) * budgetC q N b)

/-- **K3-fin** (§7.3), version (b) of `K3_LEAN_MACHBARKEIT.md` §1. Let `q ≥ 3` be odd and `A` a
`CA(N; 3, q + 2, q)` (repeated rows allowed), `d = N − q³`. For all rational `0 < ε < 1/3`, `b > 0`
and `Y ≥ 0` with `9 ε⁴ Y³ ≥ 2 B_b³ B_R`, put `L = A_q − B_S/(2ε) − Y`. If `L > 0`, then
`2 d² C_b³ ≥ 9 (1 − 3ε)³ L²`. -/
def K3FinBound : Prop :=
  ∀ (q N : ℕ), 3 ≤ q → Odd q →
    ∀ A : Fin N → Fin (q + 2) → Fin q, IsCoveringArray N 3 (q + 2) q A →
      ∀ (ε b Y : ℚ), 0 < ε → ε < 1 / 3 → 0 < b → 0 ≤ Y →
        2 * budgetB q N b ^ 3 * budgetR q N ≤ 9 * ε ^ 4 * Y ^ 3 →
        0 < marginL q N ε Y →
          9 * (1 - 3 * ε) ^ 3 * marginL q N ε Y ^ 2
            ≤ 2 * excessD q N ^ 2 * budgetC q N b ^ 3

end Can464.K3Fin
