/-
Statement file for stage 2 of LEAN-SATZ-D (supplement of 07.12.2026 to
`docs/fernziel/AUFTRAG_LEAN_SATZ_D.md` in `Justus42/covering-arrays-theory`, decision E7 of Justus):
Theorem D and its supplement without the hypothesis `FurediOutstanding q`.

Füredi's theorem enters through `furedi_sane_deletion`, copied with source and licence notice into
`DSmallFurediSane.lean` (Rob Gardiner, `renidrag/covering`, MIT). The bridge is
`DSmallFurediSaneBridge.lean`, the binding and the axiom check are in `DSmallFurediSaneChecks.lean`.

The statements of stage 1 in `DSmallChallenge.lean` are unchanged; the two statements below are new
and differ from `SatzD` and `SatzDNoPlane` only by the missing hypothesis `FurediOutstanding q`.
-/
module

public import Mathlib
public import Can464.DSmallChallenge

@[expose] public section

namespace Can464.DSmall

/-- **Theorem D** without hypothesis: for odd `q ≥ 3`, every `CA(N; 3, q + 2, q)` has
`N ≥ q³ + D(q)`. -/
def SatzDUnconditional : Prop :=
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    Odd q → 3 ≤ q → IsCoveringArray N 3 (q + 2) q A → q ^ 3 + dBound q ≤ N

/-- **Supplement** without hypothesis: if there is no projective plane of order `q ≥ 2`, every
`CA(N; 3, q + 2, q)` has `N ≥ q³ + 2q`. -/
def SatzDNoPlaneUnconditional : Prop :=
  ∀ (q N : ℕ) (A : Fin N → Fin (q + 2) → Fin q),
    2 ≤ q → ¬ HasProjectivePlaneOfOrder q → IsCoveringArray N 3 (q + 2) q A →
      q ^ 3 + 2 * q ≤ N

end Can464.DSmall
