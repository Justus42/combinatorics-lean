/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Color

/-!
# The search-tree checker for exact covers (building plan §4.4)

Setting: vertices `0, …, N − 1` (candidate words), bit sets of vertices as numbers (`Nat.testBit`).
A *pattern* `P` is a list of pairs `(column, value)`; `H P` is the set of vertices that hit it.
`conf u` is the set of vertices in conflict with `u` (sharing a pattern of the given shapes).

Claim checked by the certificate: every set `U` of vertices that is conflict free and hits every
admissible pattern (`okP P`) is one of the listed solutions `sols` (as a bit set).

The search is a stack machine `ecRun` (depth first). A state is a pair `(S, A)`: the chosen
vertices `S` and the vertices still available `A`. At a state with `A = 0` the chosen set must
be a listed solution (or the state is closed by a record as below). Otherwise the next
certificate record `(P, us)` names an admissible pattern
`P` that no chosen vertex hits, and the list `us` of *all* available vertices hitting `P` (the
kernel checks `A ∩ H P = us`); each `u ∈ us` gives the child `(S ∪ {u}, A \ conf u)`. A record
with `us = []` closes a dead branch.

Soundness (`ecRun_spec`): the invariant `ECInv U (S, A)`, "`S ⊆ U ⊆ S ∪ A`", holds at the root
and, at each node, at one of the children: `U` hits `P` in some `u`; `u ∉ S` because `S` misses
`P`, so `u ∈ A ∩ H P`, and `U \ (S ∪ {u}) ⊆ A \ conf u` because `U` is conflict free. At a state
with `A = 0` the invariant gives `U = S`.

The masks: `patMask` (intersection of the column masks `M j v`) and `confMask` (union of
`patMask` over the column sets `Ts`); `maskOk` ties the column masks to the words.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### The stack machine -/

/-- A record of the search tree: the pattern and the vertices hitting it. -/
abbrev ECRec := List (ℕ × ℕ) × List ℕ

/-- The child state for vertex `u`. -/
def ecChild (conf : ℕ → ℕ) (S A u : ℕ) : ℕ × ℕ := (S ||| 2 ^ u, A ^^^ (A &&& conf u))

/-- The checks at a node. -/
def ecNode (H : List (ℕ × ℕ) → ℕ) (okP : List (ℕ × ℕ) → Bool) (S A : ℕ) (r : ECRec) : Bool :=
  okP r.1 && S &&& H r.1 == 0 && A &&& H r.1 == rbBits r.2

/-- The search. `f` is fuel (one step per node). -/
def ecRun (H : List (ℕ × ℕ) → ℕ) (conf : ℕ → ℕ) (okP : List (ℕ × ℕ) → Bool) (sols : List ℕ) :
    ℕ → List ECRec → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | f + 1, cs, (S, A) :: st =>
    bif A == 0 && sols.contains S then ecRun H conf okP sols f cs st
    else match cs with
      | [] => false
      | r :: cs' => ecNode H okP S A r &&
          ecRun H conf okP sols f cs' (r.2.map (ecChild conf S A) ++ st)

/-- The invariant: `S ⊆ U ⊆ S ∪ A`. -/
def ECInv (U : Finset ℕ) (x : ℕ × ℕ) : Prop :=
  (∀ i, x.1.testBit i = true → i ∈ U) ∧ ∀ i ∈ U, x.1.testBit i = false → x.2.testBit i = true

section Spec

variable {H : List (ℕ × ℕ) → ℕ} {conf : ℕ → ℕ} {okP : List (ℕ × ℕ) → Bool} {sols : List ℕ}
  {U : Finset ℕ}

theorem ecInv_root {N : ℕ} (hU : ∀ i ∈ U, i < N) : ECInv U (0, 2 ^ N - 1) := by
  refine ⟨fun i h => by simp at h, fun i hi _ => ?_⟩
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (hU i hi)

theorem ecInv_leaf {S : ℕ} (h : ECInv U (S, 0)) : ∀ i, i ∈ U ↔ S.testBit i = true := by
  intro i
  refine ⟨fun hi => ?_, h.1 i⟩
  by_contra hS
  have := h.2 i hi (by simpa using hS)
  simp at this

/-- One node: some child keeps the invariant. -/
theorem ecNode_spec (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false)
    (hhit : ∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) {S A : ℕ} {r : ECRec}
    (hI : ECInv U (S, A)) (hn : ecNode H okP S A r = true) :
    ∃ u ∈ r.2, ECInv U (ecChild conf S A u) := by
  simp only [ecNode, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨hok, hS⟩, hA⟩ := hn
  obtain ⟨u, hu, hHu⟩ := hhit _ hok
  have hSu : S.testBit u = false := by
    have := congrArg (fun x => x.testBit u) hS
    simp only [Nat.testBit_land, hHu, Bool.and_true, Nat.zero_testBit] at this
    exact this
  have hAu : A.testBit u = true := hI.2 u hu hSu
  have hmem : u ∈ r.2 := by
    rw [← mem_rbBits, ← hA, Nat.testBit_land, hAu, hHu]; rfl
  refine ⟨u, hmem, fun i hi => ?_, fun i hi hS' => ?_⟩
  · simp only [ecChild, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact hI.1 i hi
    · exact hu
  · simp only [ecChild, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hS'
    have hAi := hI.2 i hi hS'.1
    have hc := hnc u hu i hi (fun h => hS'.2 h)
    simp only [ecChild, Nat.testBit_xor, Nat.testBit_land, hAi, hc]
    rfl

/-- **Search-tree checker.** -/
theorem ecRun_spec (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false)
    (hhit : ∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) :
    ∀ (f : ℕ) (cs : List ECRec) (st : List (ℕ × ℕ)), ecRun H conf okP sols f cs st = true →
      (∃ x ∈ st, ECInv U x) → ∃ m ∈ sols, ∀ i, i ∈ U ↔ m.testBit i = true := by
  intro f
  induction f with
  | zero => intro cs st h; simp [ecRun] at h
  | succ f ih =>
    intro cs st h hx
    match st, h, hx with
    | [], _, hx => simp at hx
    | (S, A) :: st, h, hx =>
      simp only [ecRun] at h
      by_cases hA : (A == 0 && sols.contains S) = true
      · rw [hA] at h
        simp only [Bool.cond_true] at h
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hA
        obtain ⟨rfl, hS⟩ := hA
        obtain ⟨x, hx, hIx⟩ := hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨S, hS, ecInv_leaf hIx⟩
        · exact ih cs st h ⟨x, hx, hIx⟩
      · rw [Bool.not_eq_true] at hA
        rw [hA] at h
        simp only [Bool.cond_false] at h
        match cs, h with
        | [], h => simp at h
        | r :: cs', h =>
          simp only [Bool.and_eq_true] at h
          refine ih cs' _ h.2 ?_
          obtain ⟨x, hx, hIx⟩ := hx
          rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨u, hu, hIu⟩ := ecNode_spec hnc hhit hIx h.1
            exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hu), hIu⟩
          · exact ⟨x, List.mem_append_right _ hx, hIx⟩

end Spec

/-! ### Masks -/

/-- The column mask of column `j`, value `v`. -/
def colMask (M : List (List ℕ)) (j v : ℕ) : ℕ := (M.getD j []).getD v 0

/-- The vertices (below `full`) hitting the pattern `P`. -/
def patMask (M : List (List ℕ)) (full : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => full
  | p :: P => colMask M p.1 p.2 &&& patMask M full P

/-- The pattern of the word `w` on the columns `T`. -/
def patOf (w : ℕ) (T : List ℕ) : List (ℕ × ℕ) := T.map fun j => (j, dgt9 w j)

/-- The vertices in conflict with the word `w`: hitting its pattern on some `T ∈ Ts`. -/
def confMask (M : List (List ℕ)) (full : ℕ) (w : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | T :: Ts => patMask M full (patOf w T) ||| confMask M full w Ts

theorem patMask_testBit (M : List (List ℕ)) (full : ℕ) (P : List (ℕ × ℕ)) (v : ℕ) :
    (patMask M full P).testBit v = true ↔
      full.testBit v = true ∧ ∀ p ∈ P, (colMask M p.1 p.2).testBit v = true := by
  induction P with
  | nil => simp [patMask]
  | cons p P ih =>
    simp only [patMask, Nat.testBit_land, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem confMask_testBit (M : List (List ℕ)) (full w : ℕ) (Ts : List (List ℕ)) (v : ℕ) :
    (confMask M full w Ts).testBit v = true ↔
      ∃ T ∈ Ts, (patMask M full (patOf w T)).testBit v = true := by
  induction Ts with
  | nil => simp [confMask]
  | cons T Ts ih =>
    simp only [confMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

/-- The mask of the words of `L` with digit `j` equal to `a`. -/
def mkMask (j a : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: L => (if dgt9 x j = a then 1 else 0) + 2 * mkMask j a L

theorem mkMask_testBit (j a : ℕ) :
    ∀ (L : List ℕ) (v : ℕ), (mkMask j a L).testBit v = true ↔
      v < L.length ∧ dgt9 (L.getD v 0) j = a := by
  intro L
  induction L with
  | nil => intro v; simp [mkMask]
  | cons x L ih =>
    intro v
    cases v with
    | zero =>
      simp only [mkMask, Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, true_and,
        List.getD_cons_zero]
      split_ifs with h <;> simp [h]
    | succ v =>
      rw [Nat.testBit_succ, show mkMask j a (x :: L) / 2 = mkMask j a L by
        simp only [mkMask]; split_ifs <;> omega, ih]
      simp

/-- The column masks of the word list `L` (length `n`). -/
def mkMasks (n : ℕ) (L : List ℕ) : List (List ℕ) :=
  (List.range n).map fun j => (List.range 9).map fun a => mkMask j a L

theorem colMask_mkMasks {n : ℕ} {L : List ℕ} {j a : ℕ} (hj : j < n) (ha : a < 9) :
    colMask (mkMasks n L) j a = mkMask j a L := by
  simp [colMask, mkMasks, hj, ha]

/-- Packed words: slot `v` of `P` (`B` bits) is `L[v]`. -/
def packChk (B : ℕ) : ℕ → List ℕ → Bool
  | P, [] => P == 0
  | P, a :: L => P % 2 ^ B == a && packChk B (P >>> B) L

theorem packChk_spec (B : ℕ) :
    ∀ (L : List ℕ) (P : ℕ), packChk B P L = true → ∀ v < L.length, slotW P B v = L.getD v 0 := by
  intro L
  induction L with
  | nil => intro P _ v hv; simp at hv
  | cons a L ih =>
    intro P h v hv
    simp only [packChk, Bool.and_eq_true, beq_iff_eq] at h
    cases v with
    | zero => simpa [slotW] using h.1
    | succ v =>
      have := ih _ h.2 v (by simpa using hv)
      simp only [slotW, Nat.shiftRight_eq_div_pow] at this ⊢
      rw [show B * (v + 1) = B + B * v by ring, pow_add, ← Nat.div_div_eq_div_mul]
      simpa using this

/-! ### Agreement on a set of columns -/

theorem agr_ge_of_agree {n : ℕ} {a b : ℕ} (T : List ℕ) (hT : T.Nodup) (hTn : ∀ j ∈ T, j < n)
    (h : ∀ j ∈ T, dgt9 a j = dgt9 b j) : T.length ≤ agr n a b := by
  rw [agr_eq, ← List.toFinset_card_of_nodup hT]
  calc T.toFinset.card = ∑ i ∈ T.toFinset, (if dgt9 a i = dgt9 b i then 1 else 0) := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun i hi => by rw [ite_eq_left_iff.mpr fun h' => absurd (h i (List.mem_toFinset.mp hi)) h']
    _ ≤ ∑ i ∈ range n, (if dgt9 a i = dgt9 b i then 1 else 0) :=
        sum_le_sum_of_subset (fun i hi => mem_range.mpr (hTn i (List.mem_toFinset.mp hi)))

/-- Column sets: each has `k` distinct columns below `n`. -/
def tsOk (n k : ℕ) (Ts : List (List ℕ)) : Bool :=
  Ts.all fun T => T.length == k && decide T.Nodup && T.all fun j => decide (j < n)

/-- The conflict hypothesis of `ecRun_spec` from agreement bounds: if any two words of `U`
agree in fewer than `k` coordinates, no vertex of `U` is in conflict with another. -/
theorem confMask_false {n N k : ℕ} {L : List ℕ} {Ts : List (List ℕ)} (hTs : tsOk n k Ts = true)
    {u v : ℕ} (hagr : agr n (L.getD u 0) (L.getD v 0) < k) :
    (confMask (mkMasks n L) (2 ^ N - 1) (L.getD u 0) Ts).testBit v = false := by
  by_contra hc
  rw [Bool.not_eq_false, confMask_testBit] at hc
  obtain ⟨T, hT, hc⟩ := hc
  simp only [tsOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTs
  obtain ⟨⟨hl, hnd⟩, hlt⟩ := hTs T hT
  rw [patMask_testBit] at hc
  have hag : ∀ j ∈ T, dgt9 (L.getD u 0) j = dgt9 (L.getD v 0) j := by
    intro j hj
    have := hc.2 (j, dgt9 (L.getD u 0) j) (List.mem_map_of_mem hj)
    simp only at this
    rw [colMask_mkMasks (hlt j hj) (show dgt9 (L.getD u 0) j < 9 from Nat.mod_lt _ (by norm_num)),
      mkMask_testBit] at this
    exact this.2.symm
  have := agr_ge_of_agree T hnd hlt hag
  omega

/-- A pattern: distinct columns below `n`, values below `9`, length `k`. -/
def patOk (n k : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  P.length == k && decide (P.map Prod.fst).Nodup && P.all fun p => decide (p.1 < n) && decide (p.2 < 9)

theorem patMask_mkMasks_testBit {n N : ℕ} {L : List ℕ} (hN : L.length = N) {P : List (ℕ × ℕ)}
    (hP : ∀ p ∈ P, p.1 < n ∧ p.2 < 9) (v : ℕ) :
    (patMask (mkMasks n L) (2 ^ N - 1) P).testBit v = true ↔
      v < N ∧ ∀ p ∈ P, dgt9 (L.getD v 0) p.1 = p.2 := by
  rw [patMask_testBit, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun p hp => ?_⟩
    have := h p hp
    rw [colMask_mkMasks (hP p hp).1 (hP p hp).2, mkMask_testBit] at this
    exact this.2
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun p hp => ?_⟩
    rw [colMask_mkMasks (hP p hp).1 (hP p hp).2, mkMask_testBit]
    exact ⟨hN ▸ hv, h p hp⟩

end MdsQ9.Chain
