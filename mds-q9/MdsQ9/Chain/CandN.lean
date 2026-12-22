/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Cand

/-!
# The candidate checker for length `n` and agreement threshold `s`

The checker of `MdsQ9/Chain/Cand.lean` (length 9, at most 2 agreements, leaves tested by
`List.contains`), generalized for stage 3 part 2 (K5):

* any length `n` and any threshold `s ≤ 3`: the counters start at `3 − s` instead of `1`, a branch
  is cut once a field reaches 4, i.e. at `s + 1` agreements;
* any leaf test `leaf : ℕ → Bool` (the certificates use bucketed lists, `bucketLeaf`).

`candN` proves: every word `u` of length `n` that agrees with every word of `R` in at most `s`
coordinates satisfies `leaf (enc u)`. The tables `tabOf`, `topOf` and the counters are those of
`Cand.lean`; only the start value changes (`rootB`).
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- `∑ i, 8^i · b`, the counters at the root with start value `b`. -/
def rootB (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: R => b + 8 * rootB b R

/-- The packed counters after `j` coordinates, start value `b`. -/
def packB (b : ℕ) : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], _, _ => 0
  | a :: R, u, j => (b + cntA a u j) + 8 * packB b R u j

/-- The checker with a leaf test. -/
def dfsL (TOP : ℕ) (leaf : ℕ → Bool) : List (List ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, e, _ => leaf e
  | row :: rows, p, e, S => (List.range 9).all fun v =>
      (S + row.getD v 0) &&& TOP != 0 || dfsL TOP leaf rows (9 * p) (e + p * v) (S + row.getD v 0)

/-- Branch `v` of a node. -/
def branchL (TOP : ℕ) (leaf : ℕ → Bool) (rows : List (List ℕ)) (p e S v : ℕ) : Bool :=
  (S + (rows.headD []).getD v 0) &&& TOP != 0 ||
    dfsL TOP leaf rows.tail (9 * p) (e + p * v) (S + (rows.headD []).getD v 0)

theorem dfsL_of_branch {TOP : ℕ} {leaf : ℕ → Bool} {rows : List (List ℕ)} {p e S : ℕ}
    (hl : rows ≠ []) (h : ∀ v < 9, branchL TOP leaf rows p e S v = true) :
    dfsL TOP leaf rows p e S = true := by
  cases rows with
  | nil => exact absurd rfl hl
  | cons row rows =>
    simp only [dfsL, List.all_eq_true, List.mem_range]
    exact h

/-- A branch whose subtree is checked branch by branch one level further down. -/
theorem branchL_of_sub {TOP : ℕ} {leaf : ℕ → Bool} {rows : List (List ℕ)} {p e S v : ℕ}
    (hl : rows.tail ≠ [])
    (h : ∀ w < 9, branchL TOP leaf rows.tail (9 * p) (e + p * v) (S + (rows.headD []).getD v 0) w
      = true) :
    branchL TOP leaf rows p e S v = true := by
  unfold branchL
  rw [dfsL_of_branch hl h, Bool.or_true]

theorem packB_succ (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) :
    packB b R u (j + 1) = packB b R u j + tabOf R j (u j) := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [packB, cntA, tabOf, ih]; ring

theorem packB_zero (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) : packB b R u 0 = rootB b R := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [packB, cntA, rootB, ih, add_zero]

theorem packB_land (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) (h : ∀ a ∈ R, b + cntA a u j ≤ 3) :
    packB b R u j &&& topOf R = 0 := by
  induction R with
  | nil => simp [packB, topOf]
  | cons a R ih =>
    have ha := h a List.mem_cons_self
    rw [packB, topOf, land_split _ _ _ _ (by omega) (by omega),
      ih fun c hc => h c (List.mem_cons_of_mem a hc)]
    have : ∀ x < 4, x &&& 4 = 0 := by decide
    rw [this _ (by omega)]

theorem dfsL_spec (n s : ℕ) (hs : s ≤ 3) (R : List ℕ) (leaf : ℕ → Bool) (u : ℕ → ℕ)
    (hu : ∀ j, u j < 9) (hc : ∀ a ∈ R, cntA a u n ≤ s) :
    ∀ (rows : List (List ℕ)) (j e S : ℕ), rows.length + j = n →
      (∀ k < rows.length, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R (j + k) v) →
      e = ∑ i ∈ range j, 9 ^ i * u i → S = packB (3 - s) R u j →
      dfsL (topOf R) leaf rows (9 ^ j) e S = true → leaf (∑ i ∈ range n, 9 ^ i * u i) = true := by
  intro rows
  induction rows with
  | nil =>
    intro j e S hj _ he _ h
    simp only [List.length_nil, zero_add] at hj
    subst hj he
    simpa [dfsL] using h
  | cons row rows ih =>
    intro j e S hj hrows he hS h
    simp only [List.length_cons] at hj
    simp only [dfsL, List.all_eq_true, List.mem_range] at h
    have hv := h (u j) (hu j)
    have hrow : row.getD (u j) 0 = tabOf R j (u j) := by
      simpa using hrows 0 (by simp) (u j) (hu j)
    rw [hrow, hS, ← packB_succ,
      packB_land _ R u (j + 1) fun a ha => by
        have := (cntA_mono a u (show j + 1 ≤ n by omega)).trans (hc a ha); omega] at hv
    simp only [bne_self_eq_false, Bool.false_or] at hv
    refine ih (j + 1) (e + 9 ^ j * u j) _ (by omega) (fun k hk v hv' => ?_)
      (by rw [sum_range_succ, he]) rfl (by rw [pow_succ, mul_comm]; exact hv)
    have := hrows (k + 1) (by simp; omega) v hv'
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

/-- **Candidate checker, length `n`, threshold `s`.** -/
theorem candN (n s : ℕ) (hs : s ≤ 3) (R : List ℕ) (leaf : ℕ → Bool) (rows : List (List ℕ))
    (TOP S0 : ℕ)
    (hrows : rows.length = n ∧ ∀ k < n, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R k v)
    (hTOP : TOP = topOf R) (hS0 : S0 = rootB (3 - s) R) (h : dfsL TOP leaf rows 1 0 S0 = true) :
    ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - s ≤ hammingDist u (dec n a)) → leaf (enc u) = true := by
  intro u hu
  rw [enc_eq_sum]
  refine dfsL_spec n s hs R leaf (seq u) (seq_lt u) (fun a ha => ?_) rows 0 0 S0 (by omega)
    (fun k hk v hv => by simpa using hrows.2 k (by omega) v hv) (by simp)
    (by rw [packB_zero, hS0]) (by rw [← hTOP]; simpa using h)
  have h1 := card_agree u (dec n a)
  have h2 := hu a ha
  rw [cntA_eq_sum]
  have : ∀ i ∈ range n, (if dgt9 a i = seq u i then 1 else 0) =
      (if seq (dec n a) i = seq u i then 1 else 0) := by
    intro i hi
    simp only [seq, show i < n from mem_range.mp hi, dite_true, dec]
  rw [sum_congr rfl this]
  omega

/-! ### Bucketed leaves -/

/-- Leaf test: `e` is in bucket `e % 81` of `Lb`. -/
def bucketLeaf (Lb : List (List ℕ)) (e : ℕ) : Bool := (Lb.getD (e % 81) []).contains e

theorem mem_flatten_of_bucketLeaf {Lb : List (List ℕ)} {e : ℕ} (h : bucketLeaf Lb e = true) :
    e ∈ Lb.flatten := by
  unfold bucketLeaf at h
  rw [List.contains_iff_mem] at h
  rw [List.mem_flatten]
  refine ⟨_, ?_, h⟩
  by_cases hl : e % 81 < Lb.length
  · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

end MdsQ9.Chain
