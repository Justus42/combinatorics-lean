/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Cover

/-!
# Closed states and the cut search (stage 4, part 2)

The search trees of K6.2 are chains: every node but the root has one child. A chain of 5 832
nodes over 11 664-bit masks is too large for one declaration (kernel time and memory). Here it is
cut into segments; a segment starts at a state `(S, A)` written as a literal.

* `ECClosed H conf okP sols x`: every vertex set `U` that is conflict free, hits every admissible
  pattern and satisfies the invariant `ECInv U x` at the state `x` is a listed solution. This is
  what `ecRun_spec` gives for the root of a search (`ecClosed_of_ecRun`).
* `ecTo H conf okP fin cs st`: the stack machine of `ecRun` without the solution test, run on the
  records `cs` from the stack `st`; when the records are used up, the stack must be `fin`.
  `ecClosed_of_ecTo`: if every state of `fin` is closed, so is every state of `st`.

So a chain is checked by segments `ecTo … [x_{k+1}] cs_k [x_k]`, the last one by `ecRun`, each in
its own declaration.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- A closed state: every admissible vertex set with the invariant at `x` is listed. -/
def ECClosed (H : List (ℕ × ℕ) → ℕ) (conf : ℕ → ℕ) (okP : List (ℕ × ℕ) → Bool) (sols : List ℕ)
    (x : ℕ × ℕ) : Prop :=
  ∀ U : Finset ℕ, (∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false) →
    (∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) → ECInv U x →
      ∃ m ∈ sols, ∀ i, i ∈ U ↔ m.testBit i = true

/-- The search stack machine run on a segment of records, ending at the stack `fin`. -/
def ecTo (H : List (ℕ × ℕ) → ℕ) (conf : ℕ → ℕ) (okP : List (ℕ × ℕ) → Bool)
    (fin : List (ℕ × ℕ)) : List ECRec → List (ℕ × ℕ) → Bool
  | [], st => st == fin
  | _ :: _, [] => false
  | r :: cs, (S, A) :: st => ecNode H okP S A r && ecTo H conf okP fin cs (r.2.map (ecChild conf S A) ++ st)

section Spec

variable {H : List (ℕ × ℕ) → ℕ} {conf : ℕ → ℕ} {okP : List (ℕ × ℕ) → Bool} {sols : List ℕ}

theorem ecTo_spec {U : Finset ℕ} (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false)
    (hhit : ∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) {fin : List (ℕ × ℕ)} :
    ∀ (cs : List ECRec) (st : List (ℕ × ℕ)), ecTo H conf okP fin cs st = true →
      (∃ x ∈ st, ECInv U x) → ∃ x ∈ fin, ECInv U x := by
  intro cs
  induction cs with
  | nil =>
    intro st h hx
    simp only [ecTo, beq_iff_eq] at h
    rwa [← h]
  | cons r cs ih =>
    intro st h hx
    match st, h, hx with
    | [], _, hx => simp at hx
    | (S, A) :: st, h, hx =>
      simp only [ecTo, Bool.and_eq_true] at h
      refine ih _ h.2 ?_
      obtain ⟨x, hx, hIx⟩ := hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨u, hu, hIu⟩ := ecNode_spec hnc hhit hIx h.1
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hu), hIu⟩
      · exact ⟨x, List.mem_append_right _ hx, hIx⟩

/-- A state from which a full search succeeds is closed. -/
theorem ecClosed_of_ecRun {f : ℕ} {cs : List ECRec} {x : ℕ × ℕ}
    (h : ecRun H conf okP sols f cs [x] = true) : ECClosed H conf okP sols x :=
  fun _ hnc hhit hI => ecRun_spec hnc hhit f cs [x] h ⟨x, List.mem_singleton_self _, hI⟩

/-- A segment ending at closed states starts at a closed state. -/
theorem ecClosed_of_ecTo {fin : List (ℕ × ℕ)} {cs : List ECRec} {x : ℕ × ℕ}
    (h : ecTo H conf okP fin cs [x] = true) (hfin : ∀ y ∈ fin, ECClosed H conf okP sols y) :
    ECClosed H conf okP sols x := by
  intro U hnc hhit hI
  obtain ⟨y, hy, hIy⟩ := ecTo_spec hnc hhit cs [x] h ⟨x, List.mem_singleton_self _, hI⟩
  exact hfin y hy U hnc hhit hIy

/-- A segment ending at one closed state. -/
theorem ecClosed_of_ecTo1 {y : ℕ × ℕ} {cs : List ECRec} {x : ℕ × ℕ}
    (h : ecTo H conf okP [y] cs [x] = true) (hy : ECClosed H conf okP sols y) :
    ECClosed H conf okP sols x :=
  ecClosed_of_ecTo h fun _ h' => by rw [List.mem_singleton.mp h']; exact hy

/-- A state with no admissible pattern left unhit and nothing available is closed if listed. -/
theorem ecClosed_leaf {S : ℕ} (h : sols.contains S = true) : ECClosed H conf okP sols (S, 0) :=
  ecClosed_of_ecRun (f := 2) (cs := []) (by simpa [ecRun] using h)

/-- **The search split at the root**, with closed children. -/
theorem ec_splitC {U : Finset ℕ}
    (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false)
    (hhit : ∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) {S A : ℕ} (hI : ECInv U (S, A))
    {r : ECRec} (hr : ecNode H okP S A r = true)
    (hsub : ∀ i < r.2.length, ECClosed H conf okP sols (ecChild conf S A (r.2.getD i 0))) :
    ∃ m ∈ sols, ∀ i, i ∈ U ↔ m.testBit i = true := by
  obtain ⟨u, hu, hIu⟩ := ecNode_spec hnc hhit hI hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have h := hsub i hi U hnc hhit
  rw [List.getD_eq_getElem _ _ hi] at h
  exact h hIu

end Spec

end MdsQ9.Chain
