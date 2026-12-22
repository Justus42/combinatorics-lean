/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# Definitions

The definitions of `Challenge.lean`, word for word (checked by `tools/compare_statements.py`). The
proof library imports this file, never `Challenge.lean`.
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

end LaguerreArcs
