/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# The MDS conjecture for alphabet size 9, under the hypothesis HP

Statement file of the project `mds-q9`. It imports only Mathlib. The proofs are in
`Solution.lean` and the folder `MdsQ9/`; the definitions below are repeated word for word in
`MdsQ9/Defs.lean` (checked by `tools/compare_statements.py`).

Building plan: `Justus42/covering-arrays-theory`, `docs/fernziel/LEAN_MDS_Q9_BAUPLAN_OPUS.md`
(stages 1–6). Decision of Justus (21.12.2026): the only named hypothesis is **HP** (every 4-MOLS(9)
contains a planar Latin square, see `HP`) instead of H4 (completeness of the 96 species of
Egan–Wanless). The step HP ⇒ H4 (computation B4, `docs/fernziel/B4_PLANAR_OPUS.md`) is a later
chain step of its own (stage 4); the 96 representatives of H4 are then proof data, not part of
this statement.

## Statements

* `mds_q9`: **HP ⇒ E**, the main theorem. **Not yet proved** (stages 3–5 of the building plan);
  listed in `tools/pending-theorems.json`, so CI requires no solution for it yet.
* `mds_q9_of_length_eleven`: **stage 1**: E follows from the nonexistence of
  `(11, 9^t, 12 − t)` codes for `t = 4, …, 7`. Proved: the cases `t = 2` (MOLS bound),
  `t = 3` (Theorem D of `bush-excess`, i.e. Bush's bound), `t = 8` (parity) and `t ≥ 9` (sphere
  packing) and the reduction (alphabet change, puncturing) are in `MdsQ9/Reduction/`.

## Conventions

* A code is a `Finset` of words `Fin n → α`, so it has no repeated words; `IsCode C M d` says
  `|C| = M` and minimum distance at least `d`. Minimum distance *at least* `n − k + 1` (rather
  than exactly) makes E formally stronger; by the Singleton bound it is the same.
* E (`MdsConjectureQ9`) is stated for an arbitrary alphabet with 9 symbols; the hypotheses `t = 4,
  …, 7` of `mds_q9_of_length_eleven` and HP are stated over `Fin 9`, which is no restriction.
* Code equivalence (`CodeEquiv`) is a coordinate permutation together with a symbol permutation in
  each coordinate; for Latin squares, read as codes of length 3, this is paratopy.
-/

@[expose] public section

namespace MdsQ9

/-- `IsCode C M d`: the set `C` of words of length `n` over the alphabet `α` has exactly `M` words,
and any two different words of `C` differ in at least `d` coordinates (Hamming distance). An
`(n, M, d)` code in the usual notation. -/
def IsCode {α : Type} [DecidableEq α] {n : ℕ} (C : Finset (Fin n → α)) (M d : ℕ) : Prop :=
  C.card = M ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- **E**, the MDS conjecture for alphabet size 9 (nonlinear form): every `(n, 9^k, n − k + 1)`
code over an alphabet with 9 symbols, with `k ≥ 2` and minimum distance `n − k + 1 ≥ 3`, has length
`n ≤ 10`. Equivalently: there is no MDS code over 9 symbols with `n ≥ 11`, `k ≥ 2` and `d ≥ 3`.
The alphabet is arbitrary, the code need not be linear. -/
def MdsConjectureQ9 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 9 →
    ∀ (n k : ℕ) (C : Finset (Fin n → α)), 2 ≤ k → 3 ≤ n - k + 1 →
      IsCode C (9 ^ k) (n - k + 1) → n ≤ 10

/-- `CodeEquiv C D`: the code `D` arises from the code `C` by a permutation `σ` of the coordinates
and a permutation `π j` of the symbols in each coordinate `j`. For codes of length 3 with 81
words (Latin squares of order 9, read as the words `(row, column, symbol)`) this is paratopy. -/
def CodeEquiv {n : ℕ} (C D : Finset (Fin n → Fin 9)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)),
    D = C.image fun w j => π j (w (σ j))

/-- The 11 planar Latin squares of order 9 (Owens–Preece, types a–k): one representative of each
paratopy class of Latin squares whose 3-net lies in an affine plane of order 9. Square `p` has the
symbol `(planarSquares.getD p []).getD (9 * r + c) 0` in row `r` and column `c`. Data:
`Justus42/covering-arrays-theory`, commit `bc925e252942040cbd2e1e84da93c20a7370a5b9`, files
`scripts/fernziel/b4_planar/input/P0.txt` … `P10.txt` (first line each; list position `p` is file
`P<p>.txt`); the assignment of `P0` … `P10` to the letters a–k is not made. SHA-256 of the 11
squares as 11 lines of 81 digits (each line ended by a newline):
`a3e486f53793dc64b211919fcbfab81aee9a81d9288523142ffe499ef35161f6`, checked by
`tools/compare_statements.py`. -/
def planarSquares : List (List ℕ) := [
  [
    8, 1, 4, 6, 2, 7, 3, 5, 0,
    0, 8, 3, 2, 7, 6, 5, 4, 1,
    6, 7, 8, 4, 3, 5, 0, 1, 2,
    4, 5, 6, 8, 0, 1, 2, 7, 3,
    5, 3, 7, 1, 8, 0, 6, 2, 4,
    3, 4, 2, 0, 1, 8, 7, 6, 5,
    7, 2, 1, 5, 4, 3, 8, 0, 6,
    2, 6, 0, 3, 5, 4, 1, 8, 7,
    1, 0, 5, 7, 6, 2, 4, 3, 8],
  [
    8, 1, 4, 2, 3, 7, 5, 6, 0,
    0, 8, 3, 4, 2, 6, 7, 5, 1,
    6, 7, 8, 0, 1, 5, 3, 4, 2,
    5, 6, 1, 8, 0, 4, 2, 7, 3,
    7, 5, 0, 1, 8, 3, 6, 2, 4,
    3, 4, 2, 6, 7, 8, 0, 1, 5,
    2, 3, 7, 5, 4, 1, 8, 0, 6,
    4, 2, 6, 3, 5, 0, 1, 8, 7,
    1, 0, 5, 7, 6, 2, 4, 3, 8],
  [
    0, 5, 8, 4, 1, 7, 2, 3, 6,
    2, 1, 3, 7, 5, 8, 0, 6, 4,
    6, 8, 2, 1, 7, 0, 4, 5, 3,
    1, 2, 7, 3, 0, 6, 8, 4, 5,
    3, 6, 5, 8, 4, 1, 7, 2, 0,
    8, 4, 1, 2, 6, 5, 3, 0, 7,
    4, 7, 0, 5, 3, 2, 6, 8, 1,
    5, 0, 4, 6, 8, 3, 1, 7, 2,
    7, 3, 6, 0, 2, 4, 5, 1, 8],
  [
    8, 0, 7, 5, 2, 6, 4, 3, 1,
    1, 8, 4, 7, 6, 3, 5, 2, 0,
    7, 4, 8, 3, 1, 5, 6, 0, 2,
    3, 5, 1, 8, 0, 7, 2, 6, 4,
    4, 2, 6, 0, 8, 1, 7, 5, 3,
    6, 3, 2, 1, 4, 8, 0, 7, 5,
    5, 6, 0, 2, 3, 4, 8, 1, 7,
    2, 7, 3, 4, 5, 0, 1, 8, 6,
    0, 1, 5, 6, 7, 2, 3, 4, 8],
  [
    0, 8, 4, 7, 1, 3, 5, 6, 2,
    5, 1, 6, 4, 8, 2, 0, 3, 7,
    7, 3, 2, 0, 5, 6, 8, 1, 4,
    8, 0, 5, 3, 2, 7, 1, 4, 6,
    3, 6, 1, 8, 4, 0, 7, 2, 5,
    2, 4, 7, 1, 6, 5, 3, 8, 0,
    4, 7, 0, 2, 3, 8, 6, 5, 1,
    1, 5, 8, 6, 0, 4, 2, 7, 3,
    6, 2, 3, 5, 7, 1, 4, 0, 8],
  [
    1, 6, 3, 0, 5, 7, 2, 4, 8,
    3, 0, 7, 4, 6, 2, 5, 8, 1,
    8, 3, 2, 6, 0, 4, 7, 1, 5,
    5, 1, 6, 3, 8, 0, 4, 7, 2,
    0, 7, 4, 2, 3, 8, 1, 5, 6,
    7, 5, 0, 8, 1, 3, 6, 2, 4,
    4, 2, 8, 5, 7, 1, 3, 6, 0,
    2, 8, 5, 1, 4, 6, 0, 3, 7,
    6, 4, 1, 7, 2, 5, 8, 0, 3],
  [
    8, 6, 4, 1, 7, 3, 5, 0, 2,
    7, 1, 3, 4, 2, 8, 0, 6, 5,
    2, 7, 1, 6, 5, 0, 3, 8, 4,
    5, 2, 7, 8, 0, 6, 1, 4, 3,
    4, 8, 6, 0, 3, 5, 7, 2, 1,
    3, 4, 5, 2, 8, 7, 6, 1, 0,
    1, 3, 0, 5, 4, 2, 8, 7, 6,
    6, 0, 8, 3, 1, 4, 2, 5, 7,
    0, 5, 2, 7, 6, 1, 4, 3, 8],
  [
    8, 0, 6, 5, 2, 7, 1, 3, 4,
    1, 4, 2, 8, 3, 0, 5, 6, 7,
    5, 7, 3, 1, 6, 4, 8, 2, 0,
    4, 1, 5, 7, 0, 3, 2, 8, 6,
    7, 3, 8, 2, 5, 6, 4, 0, 1,
    2, 6, 0, 4, 8, 1, 7, 5, 3,
    3, 2, 4, 6, 1, 5, 0, 7, 8,
    6, 5, 7, 0, 4, 8, 3, 1, 2,
    0, 8, 1, 3, 7, 2, 6, 4, 5],
  [
    8, 5, 4, 0, 2, 7, 6, 1, 3,
    1, 7, 6, 3, 0, 2, 4, 5, 8,
    5, 1, 8, 2, 6, 4, 7, 3, 0,
    6, 2, 5, 1, 4, 3, 0, 8, 7,
    7, 3, 0, 5, 8, 1, 2, 4, 6,
    2, 6, 1, 7, 3, 8, 5, 0, 4,
    0, 4, 2, 8, 5, 6, 3, 7, 1,
    4, 8, 3, 6, 7, 0, 1, 2, 5,
    3, 0, 7, 4, 1, 5, 8, 6, 2],
  [
    0, 6, 3, 8, 1, 2, 4, 5, 7,
    1, 8, 4, 5, 2, 0, 7, 6, 3,
    8, 7, 1, 4, 6, 5, 0, 3, 2,
    2, 5, 7, 6, 0, 1, 3, 8, 4,
    7, 2, 8, 1, 4, 3, 6, 0, 5,
    5, 4, 2, 3, 8, 6, 1, 7, 0,
    4, 1, 5, 0, 3, 7, 8, 2, 6,
    3, 0, 6, 2, 7, 4, 5, 1, 8,
    6, 3, 0, 7, 5, 8, 2, 4, 1],
  [
    5, 2, 3, 0, 1, 8, 4, 7, 6,
    3, 7, 5, 8, 6, 0, 2, 1, 4,
    8, 6, 0, 3, 4, 5, 7, 2, 1,
    0, 8, 6, 4, 2, 1, 5, 3, 7,
    7, 5, 1, 6, 0, 4, 3, 8, 2,
    2, 3, 4, 1, 7, 6, 8, 5, 0,
    6, 0, 8, 7, 5, 2, 1, 4, 3,
    1, 4, 7, 2, 8, 3, 6, 0, 5,
    4, 1, 2, 5, 3, 7, 0, 6, 8]]

/-- The planar square `p` as a code of length 3 with 81 words `(r, c, symbol)`. -/
def planarCode (p : ℕ) : Finset (Fin 3 → Fin 9) :=
  Finset.univ.image fun rc : Fin 9 × Fin 9 =>
    ![rc.1, rc.2, Fin.ofNat 9 ((planarSquares.getD p []).getD (9 * rc.1.val + rc.2.val) 0)]

/-- **HP**: every 4-MOLS(9), read as a `(6, 9², 5)` code over `Fin 9`, has three coordinates whose
Latin square is paratopic to one of the 11 planar squares. (`e` picks the three coordinates; the
restriction of `C` to them is a code of length 3 with 81 words.) -/
def HP : Prop :=
  ∀ C : Finset (Fin 6 → Fin 9), IsCode C 81 5 →
    ∃ (e : Fin 3 ↪ Fin 6) (p : ℕ), p < 11 ∧ CodeEquiv (C.image fun w => w ∘ e) (planarCode p)

/-- **Main theorem** (target of stages 3–5 of the building plan; not yet proved, see
`tools/pending-theorems.json`): under HP, there is no MDS code over 9 symbols with `n ≥ 11`,
`k ≥ 2` and `d ≥ 3`. -/
theorem mds_q9 :
  HP → MdsConjectureQ9 := by
  sorry

/-- **Stage 1**: E holds as soon as there is no `(11, 9^t, 12 − t)` code over `Fin 9` for
`t = 4, 5, 6, 7`. The remaining cases `t = 2, 3, 8` and `t ≥ 9` are proved by hand (MOLS bound,
Theorem D of `bush-excess`, parity, sphere packing). -/
theorem mds_q9_of_length_eleven :
  (∀ t : ℕ, 4 ≤ t → t ≤ 7 → ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ t) (12 - t)) →
    MdsConjectureQ9 := by
  sorry

end MdsQ9
