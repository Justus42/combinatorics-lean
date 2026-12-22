/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.SatzK
public import LaguerreArcs.Axiomatic
public import LaguerreArcs.Mds

/-!
# Solution

Each theorem below has exactly the statement of the theorem of the same name in `Challenge.lean`,
built on the definitions of `LaguerreArcs/Defs.lean` (word for word those of `Challenge.lean`).
The proofs are in `LaguerreArcs/SatzK.lean` (Satz K), `LaguerreArcs/Corollary.lean` (the
reductions of the corollaries to Satz K), `LaguerreArcs/Axiomatic.lean` (Satz K for Laguerre planes
in the axiomatic sense, by translation into the orthogonal-array form) and `LaguerreArcs/Mds.lean`
(the MDS-code form, by `no_oa_four`).
-/

@[expose] public section

namespace LaguerreArcs

universe u

/-- **Satz K.** A Laguerre plane of odd order `q` (an orthogonal array of strength 3 and index 1 on
`q + 1` columns over `q` symbols) with a `(q + 1)`-arc has `q ≤ 5`. -/
theorem no_arc :
  ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →
    ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5 :=
  satz_k

/-- For odd `q ≥ 7` there is no orthogonal array of strength 4 and index 1 with `q + 2` columns
over `q` symbols. -/
theorem no_oa_four :
  ∀ (q : ℕ), Odd q → 7 ≤ q → ∀ C : Finset (Fin (q + 2) → Fin q), ¬ IsOA 4 C :=
  no_oa_four_proof

/-- For odd `q ≥ 7` an orthogonal array of strength `t ≥ 4` and index 1 over `q` symbols has at
most `q + t - 3` columns. -/
theorem oa_length_le :
  ∀ (q t n : ℕ), Odd q → 7 ≤ q → 4 ≤ t → ∀ C : Finset (Fin n → Fin q), IsOA t C →
    n ≤ q + t - 3 :=
  oa_length_le_proof

/-- **Satz K for Laguerre planes in the axiomatic sense.** A finite Laguerre plane of odd order `q`
(`LaguerrePlane`, axioms (L1)–(L4)) with a `(q + 1)`-arc has `q ≤ 5`. -/
theorem no_arc_laguerrePlane :
  ∀ (Point : Type u) (L : LaguerrePlane Point) (q : ℕ), L.IsFiniteOfOrder q → Odd q →
    ∀ A : Set Point, L.IsArc (q + 1) A → q ≤ 5 :=
  no_arc_laguerrePlane_proof

/-- **MDS form of `no_oa_four`.** For odd `q ≥ 7` there is no code `C` of length `q + 2` over an
alphabet of `q` symbols with `q ^ 4` words and minimum Hamming distance at least `q - 1` (Mathlib's
`hammingDist`), that is, no `(q + 2, q ^ 4, q - 1)_q` code. -/
theorem no_mds_code :
  ∀ (q : ℕ), Odd q → 7 ≤ q → ¬ ∃ C : Finset (Fin (q + 2) → Fin q), C.card = q ^ 4 ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q - 1 ≤ hammingDist u v :=
  no_mds_code_proof

end LaguerreArcs
