/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# No `(q + 1)`-arcs in Laguerre planes of odd order `q ≥ 7`

Statement file of the project `laguerre-arcs`. It imports only Mathlib. The proofs are in
`Solution.lean` and the folder `LaguerreArcs/`; the definitions below are repeated word for word in
`LaguerreArcs/Defs.lean` (checked by `tools/compare_statements.py`).

Source: `Justus42/covering-arrays-theory`, `docs/fernziel/T4_X_EBENE_FABLE.md` (Satz K, §§1–4) and
its read-through `docs/fernziel/T4_GEGENLESE_SATZ_K_DOT.md`.

## The objects, in the language of orthogonal arrays

* A **Laguerre plane of order `q`** in index-1 form is an orthogonal array of strength 3 and
  index 1 on `q + 1` columns over `q` symbols, `L : Finset (Fin (q + 1) → Fin q)` with
  `IsOA 3 L`. The generators are the columns `j`, the points the pairs `(j, a)` (so every
  generator has `q` points), the circles the words `w ∈ L`, and the circle `w` passes through the
  point `(j, a)` iff `w j = a`. So every circle is a transversal of the generators, and three
  points on three different generators lie on exactly one circle (`IsOA 3`).
* A **`(q + 1)`-arc** is a transversal `K : Fin (q + 1) → Fin q` (one point on every generator)
  with at most three points on every circle (`IsArc L K`).

## Statements

* `no_arc` (**Satz K**): if `q` is odd and a Laguerre plane of order `q` has a `(q + 1)`-arc, then
  `q ≤ 5`.
* `no_oa_four`: for odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1 with `q + 2`
  columns over `q` symbols (equivalently, no `(q + 2, q^4, q - 1)_q` code).
* `oa_length_le`: for odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1 over `q`
  symbols has at most `q + t - 3` columns.

## Sanity check (`Additional.lean`)

For `q = 3` the hypotheses of `no_arc` are satisfiable: the code `Σ xᵢ = 0` of length 5 over
`Fin 3` is an orthogonal array of strength 4 and index 1 with `q + 2 = 5` columns, its layer
`{w : Fin 4 → Fin 3 | Σ wᵢ = 0}` is a Laguerre plane of order 3 and every word with `Σ Kᵢ ≠ 0` is a
4-arc of it. So `no_arc` gives only `3 ≤ 5` there, and `no_oa_four` needs `q ≥ 5` (the case
`q = 5` is known from the literature and not part of this project).

## Conventions

* `IsOA t C` quantifies over every set `S` of exactly `t` columns and every word `a`: exactly one
  word of `C` agrees with `a` on `S`. `C` is a `Finset`, so it has no repeated words.
* The alphabet is `Fin q`; for a Laguerre plane or an orthogonal array over another alphabet with
  `q` symbols, rename the symbols.
-/

@[expose] public section

namespace LaguerreArcs

/-- `IsOA t C`: the set `C` of words of length `n` over the alphabet `Fin q` is an orthogonal array
of strength `t` and index 1: for every set `S` of `t` coordinates and every word `a`, exactly one
word of `C` agrees with `a` on all coordinates of `S`. -/
def IsOA {n q : ℕ} (t : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ S : Finset (Fin n), S.card = t → ∀ a : Fin n → Fin q, ∃! w, w ∈ C ∧ ∀ j ∈ S, w j = a j

/-- `IsArc L K`: the word `K` (a transversal of the generators of the Laguerre plane `L`: one point
`(j, K j)` on every generator `j`) has at most three points on every circle of `L`, that is, it
agrees with every word of `L` in at most three coordinates. -/
def IsArc {q : ℕ} (L : Finset (Fin (q + 1) → Fin q)) (K : Fin (q + 1) → Fin q) : Prop :=
  ∀ w ∈ L, (Finset.univ.filter fun j => w j = K j).card ≤ 3

/-- **Satz K.** A Laguerre plane of odd order `q` (an orthogonal array of strength 3 and index 1 on
`q + 1` columns over `q` symbols) with a `(q + 1)`-arc has `q ≤ 5`. -/
theorem no_arc :
  ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
    ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5 := by
  sorry

/-- For odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1 with `q + 2` columns
over `q` symbols. -/
theorem no_oa_four :
  ∀ (q : ℕ), Odd q → 7 ≤ q → ∀ C : Finset (Fin (q + 2) → Fin q), ¬ IsOA 4 C := by
  sorry

/-- For odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1 over `q` symbols has at
most `q + t - 3` columns. -/
theorem oa_length_le :
  ∀ (q t n : ℕ), Odd q → 7 ≤ q → 4 ≤ t → ∀ C : Finset (Fin n → Fin q), IsOA t C →
    n ≤ q + t - 3 := by
  sorry

end LaguerreArcs
