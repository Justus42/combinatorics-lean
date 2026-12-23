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

## The objects

### In the language of orthogonal arrays

* A **Laguerre plane of order `q`** in index-1 form is an orthogonal array of strength 3 and
  index 1 on `q + 1` columns over `q` symbols, `L : Finset (Fin (q + 1) → Fin q)` with
  `IsOA 3 L`. The generators are the columns `j`, the points the pairs `(j, a)` (so every
  generator has `q` points), the circles the words `w ∈ L`, and the circle `w` passes through the
  point `(j, a)` iff `w j = a`. So every circle is a transversal of the generators, and three
  points on three different generators lie on exactly one circle (`IsOA 3`).
* A **`(q + 1)`-arc** is a transversal `K : Fin (q + 1) → Fin q` (one point on every generator)
  with at most three points on every circle (`IsArc L K`).

### Axiomatically

* A **Laguerre plane** (`LaguerrePlane`) in the standard form of Benz and Steinke: points, circles
  (sets of points) and a parallelism (an equivalence relation on the points, whose classes are the
  generators) with the axioms (L1) three pairwise non-parallel points lie on exactly one circle,
  (L2) touching, (L3) every circle meets every generator in exactly one point, (L4) richness.
* It is **finite of order `q`** (`LaguerrePlane.IsFiniteOfOrder`) if it has finitely many
  generators and every generator has `q` points.
* A **`k`-arc** (`LaguerrePlane.IsArc`) is a set of `k` pairwise non-parallel points with at most
  three on every circle.

### As codes

* A code of length `q + 2` over `Fin q` with `q ^ 4` words and minimum Hamming distance (Mathlib's
  `hammingDist`) at least `q - 1` is a `(q + 2, q ^ 4, q - 1)_q` code, an MDS code of dimension 4
  (not assumed linear).

## Statements

* `no_arc` (**Satz K**): if `q` is odd and a Laguerre plane of order `q` has a `(q + 1)`-arc, then
  `q ≤ 5`.
* `no_oa_four`: for odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1 with `q + 2`
  columns over `q` symbols (equivalently, no `(q + 2, q^4, q - 1)_q` code).
* `oa_length_le`: for odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1 over `q`
  symbols has at most `q + t - 3` columns.
* `no_arc_laguerrePlane` (**Satz K for axiomatic Laguerre planes**): a finite Laguerre plane of odd
  order `q` with a `(q + 1)`-arc has `q ≤ 5`.
* `no_mds_code` (**MDS form of `no_oa_four`**): for odd `q ≥ 7` there is no
  `(q + 2, q ^ 4, q - 1)_q` code.

## Sanity check (`Additional.lean`)

For `q = 3` the hypotheses of `no_arc` are satisfiable: the code `Σ xᵢ = 0` of length 5 over
`Fin 3` is an orthogonal array of strength 4 and index 1 with `q + 2 = 5` columns, its layer
`{w : Fin 4 → Fin 3 | Σ wᵢ = 0}` is a Laguerre plane of order 3 and every word with `Σ Kᵢ ≠ 0` is a
4-arc of it. So `no_arc` gives only `3 ≤ 5` there, and `no_oa_four` needs `q ≥ 5` (the case
`q = 5` is known from the literature and not part of this project). The graphs of the words of
such an orthogonal array are the circles of a Laguerre plane in the sense of `LaguerrePlane`, so
the hypotheses of `no_arc_laguerrePlane` are satisfiable as well (`q = 3`). For `q = 7` the doubly
extended Reed–Solomon codes over `ZMod 7` give a Laguerre plane of order 7 and an orthogonal array
of strength 4 and index 1 with `q + 1 = 8` columns.

## Conventions

* `IsOA t C` quantifies over every set `S` of exactly `t` columns and every word `a`: exactly one
  word of `C` agrees with `a` on `S`. `C` is a `Finset`, so it has no repeated words.
* The alphabet is `Fin q`; for a Laguerre plane or an orthogonal array over another alphabet with
  `q` symbols, rename the symbols. In `LaguerrePlane` the points form an arbitrary type.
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

/-- **Satz K for Laguerre planes in the axiomatic sense.** A finite Laguerre plane of odd order `q`
(`LaguerrePlane`, axioms (L1)–(L4)) with a `(q + 1)`-arc has `q ≤ 5`. -/
theorem no_arc_laguerrePlane :
  ∀ (Point : Type u) (L : LaguerrePlane Point) (q : ℕ), L.IsFiniteOfOrder q → Odd q →
    ∀ A : Set Point, L.IsArc (q + 1) A → q ≤ 5 := by
  sorry

/-- **MDS form of `no_oa_four`.** For odd `q ≥ 7` there is no code `C` of length `q + 2` over an
alphabet of `q` symbols with `q ^ 4` words and minimum Hamming distance at least `q - 1` (Mathlib's
`hammingDist`), that is, no `(q + 2, q ^ 4, q - 1)_q` code. -/
theorem no_mds_code :
  ∀ (q : ℕ), Odd q → 7 ≤ q → ¬ ∃ C : Finset (Fin (q + 2) → Fin q), C.card = q ^ 4 ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q - 1 ≤ hammingDist u v := by
  sorry

end LaguerreArcs
