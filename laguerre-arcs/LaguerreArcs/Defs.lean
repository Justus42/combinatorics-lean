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

universe u

/-- A **Laguerre plane** in the standard axiomatic form (W. Benz, *Vorlesungen über Geometrie der
Algebren*, Springer 1973; G. F. Steinke, *Topological circle geometries*, in F. Buekenhout (ed.),
*Handbook of Incidence Geometry*, North-Holland 1995, axioms (L1)–(L4)): a set of points, a set of
circles (subsets of the point set) and an equivalence relation `Par` on the points, the
parallelism, whose classes are the generators, such that
* (L1) three pairwise non-parallel points lie on exactly one circle;
* (L2) (touching) for every circle `c`, every point `p` on `c` and every point `r` not on `c` and
  not parallel to `p` there is exactly one circle `d` through `r` that touches `c` at `p`, that is,
  `c ∩ d = {p}`;
* (L3) every circle meets every generator in exactly one point;
* (L4) (richness) some circle has at least three points, and some point is not on it. -/
structure LaguerrePlane (Point : Type u) where
  /-- The circles, as sets of points. -/
  circles : Set (Set Point)
  /-- Parallelism of points; its classes are the generators. -/
  Par : Point → Point → Prop
  /-- Parallelism is an equivalence relation. -/
  par_equivalence : Equivalence Par
  /-- (L1) Three pairwise non-parallel points lie on exactly one circle. -/
  three_points : ∀ p₁ p₂ p₃ : Point, ¬ Par p₁ p₂ → ¬ Par p₁ p₃ → ¬ Par p₂ p₃ →
    ∃! c, c ∈ circles ∧ p₁ ∈ c ∧ p₂ ∈ c ∧ p₃ ∈ c
  /-- (L2) Touching: through a point `r` not on the circle `c` and not parallel to the point `p`
  of `c` there is exactly one circle `d` with `c ∩ d = {p}`. -/
  touching : ∀ c ∈ circles, ∀ p ∈ c, ∀ r ∉ c, ¬ Par p r →
    ∃! d, d ∈ circles ∧ r ∈ d ∧ c ∩ d = {p}
  /-- (L3) Every circle meets every generator (the class of `p`) in exactly one point. -/
  meets_generator : ∀ c ∈ circles, ∀ p : Point, ∃! r, Par p r ∧ r ∈ c
  /-- (L4) Richness: some circle has at least three points, and some point is not on it. -/
  rich : ∃ c ∈ circles, 3 ≤ c.encard ∧ ∃ p, p ∉ c

/-- The generator through the point `p`: the class of `p` under parallelism. -/
def LaguerrePlane.generator {Point : Type u} (L : LaguerrePlane Point) (p : Point) :
    Set Point :=
  {r | L.Par p r}

/-- `L.IsFiniteOfOrder q`: the Laguerre plane `L` is finite of order `q`, that is, it has finitely
many generators and every generator has exactly `q` points. (Then there are `q + 1` generators and
every circle has `q + 1` points; these counts are not part of the definition.) -/
def LaguerrePlane.IsFiniteOfOrder {Point : Type u} (L : LaguerrePlane Point) (q : ℕ) :
    Prop :=
  (Set.range L.generator).Finite ∧ ∀ p : Point, (L.generator p).encard = q

/-- `L.IsArc k A`: the set `A` is a `k`-arc of the Laguerre plane `L`: it has `k` points, no two of
them are parallel, and every circle contains at most three of them. -/
def LaguerrePlane.IsArc {Point : Type u} (L : LaguerrePlane Point) (k : ℕ) (A : Set Point) :
    Prop :=
  A.encard = k ∧ A.Pairwise (fun p r => ¬ L.Par p r) ∧ ∀ c ∈ L.circles, (c ∩ A).encard ≤ 3

end LaguerreArcs
