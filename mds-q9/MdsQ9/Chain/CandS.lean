/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.CandN

/-!
# The candidate checker with the candidates in search order (stage 4)

`dfsL` of `MdsQ9/Chain/CandN.lean` tests each leaf by a search in a bucket of the candidate list.
For the large candidate sets of K6 (up to 52 488 words) the leaf tests dominated the kernel time.
Here the depth-first search runs through the candidate list in the order in which it reaches the
leaves (digit 0 first, then digit 1, …): `dfsS` carries the rest of the list, and a leaf only
compares its number with the head of the rest and drops it. A node runs its 9 branches in turn
(`List.foldl` over `Option`); a branch cut by the counters leaves the rest unchanged.

`candS` proves, as `candN`: every word `u` of length `n` that agrees with every word of `R` in at
most `s` coordinates is in the list. The 9 branches of the root are checked separately, branch
`v` against its own sublist `Ls[v]` (the candidates with digit 0 equal to `v`), which it must use
up exactly; the candidate list is `Ls.flatten`.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- The checker. `dfsS TOP rows p e S r`: as `dfsL` (tables `rows` of the remaining coordinates,
`p = 9^j`, prefix number `e`, packed counters `S`), with the rest `r` of the candidate list; the
result is the rest after this subtree, `none` on a failed leaf. -/
def dfsS (TOP : ℕ) : List (List ℕ) → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, e, _, r => match r with
    | a :: r' => bif Nat.beq a e then some r' else none
    | [] => none
  | row :: rows, p, e, S, r => (List.range 9).foldl (fun acc v => acc.bind fun r =>
      bif (S + row.getD v 0) &&& TOP != 0 then some r
      else dfsS TOP rows (9 * p) (e + p * v) (S + row.getD v 0) r) (some r)

/-- `true` iff the search used up the list. -/
def doneS : Option (List ℕ) → Bool
  | some [] => true
  | _ => false

/-- Branch `v` of the root, checked against the sublist `r`. -/
def branchS (TOP : ℕ) (rows : List (List ℕ)) (S0 v : ℕ) (r : List ℕ) : Bool :=
  (S0 + (rows.headD []).getD v 0) &&& TOP != 0 ||
    doneS (dfsS TOP rows.tail 9 v (S0 + (rows.headD []).getD v 0) r)

section Fold

variable {f : ℕ → List ℕ → Option (List ℕ)}

theorem foldl_bind_none : ∀ vs : List ℕ,
    vs.foldl (fun acc v => acc.bind (f v)) none = none := by
  intro vs
  induction vs with
  | nil => rfl
  | cons w vs ih => simpa [List.foldl] using ih

theorem foldl_bind_suffix (hf : ∀ v x y, f v x = some y → y <:+ x) :
    ∀ (vs : List ℕ) (r out : List ℕ),
      vs.foldl (fun acc v => acc.bind (f v)) (some r) = some out → out <:+ r := by
  intro vs
  induction vs with
  | nil => intro r out h; simp only [List.foldl, Option.some.injEq] at h; subst h; exact List.suffix_refl _
  | cons w vs ih =>
    intro r out h
    simp only [List.foldl, Option.bind_some] at h
    cases hw : f w r with
    | none => rw [hw, foldl_bind_none] at h; exact absurd h (by simp)
    | some r1 => rw [hw] at h; exact (ih r1 out h).trans (hf w r r1 hw)

theorem foldl_bind_step (hf : ∀ v x y, f v x = some y → y <:+ x) :
    ∀ (vs : List ℕ) (r out : List ℕ),
      vs.foldl (fun acc v => acc.bind (f v)) (some r) = some out →
        ∀ v ∈ vs, ∃ x, x <:+ r ∧ ∃ y, f v x = some y := by
  intro vs
  induction vs with
  | nil => intro _ _ _ v hv; simp at hv
  | cons w vs ih =>
    intro r out h v hv
    simp only [List.foldl, Option.bind_some] at h
    cases hw : f w r with
    | none => rw [hw, foldl_bind_none] at h; exact absurd h (by simp)
    | some r1 =>
      rw [hw] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨r, List.suffix_refl _, r1, hw⟩
      · obtain ⟨x, hx, y, hy⟩ := ih r1 out h v hv
        exact ⟨x, hx.trans (hf w r r1 hw), y, hy⟩

end Fold

theorem dfsS_suffix (TOP : ℕ) :
    ∀ (rows : List (List ℕ)) (p e S : ℕ) (r out : List ℕ), dfsS TOP rows p e S r = some out →
      out <:+ r := by
  intro rows
  induction rows with
  | nil =>
    intro p e S r out h
    match r, h with
    | a :: r', h =>
      simp only [dfsS] at h
      cases hb : Nat.beq a e
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        exact List.suffix_cons a r'
    | [], h => simp [dfsS] at h
  | cons row rows ih =>
    intro p e S r out h
    simp only [dfsS] at h
    refine foldl_bind_suffix (fun v x y hxy => ?_) _ r out h
    cases hc : (S + row.getD v 0) &&& TOP != 0
    · rw [hc] at hxy; exact ih _ _ _ x y hxy
    · rw [hc] at hxy; simp only [Bool.cond_true, Option.some.injEq] at hxy; subst hxy
      exact List.suffix_refl _

theorem dfsS_spec (n s : ℕ) (hs : s ≤ 3) (R : List ℕ) (u : ℕ → ℕ) (hu : ∀ j, u j < 9)
    (hc : ∀ a ∈ R, cntA a u n ≤ s) :
    ∀ (rows : List (List ℕ)) (j e S : ℕ) (r out : List ℕ), rows.length + j = n →
      (∀ k < rows.length, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R (j + k) v) →
      e = ∑ i ∈ range j, 9 ^ i * u i → S = packB (3 - s) R u j →
      dfsS (topOf R) rows (9 ^ j) e S r = some out → (∑ i ∈ range n, 9 ^ i * u i) ∈ r := by
  intro rows
  induction rows with
  | nil =>
    intro j e S r out hj _ he _ h
    simp only [List.length_nil, zero_add] at hj
    subst hj he
    match r, h with
    | a :: r', h =>
      simp only [dfsS] at h
      cases hb : Nat.beq a (∑ i ∈ range j, 9 ^ i * u i)
      · rw [hb] at h; simp at h
      · rw [Nat.beq_eq] at hb; rw [hb]; exact List.mem_cons_self
    | [], h => simp [dfsS] at h
  | cons row rows ih =>
    intro j e S r out hj hrows he hS h
    simp only [List.length_cons] at hj
    simp only [dfsS] at h
    have hsuf : ∀ v x y, (fun v r => bif (S + row.getD v 0) &&& topOf R != 0 then some r
        else dfsS (topOf R) rows (9 * 9 ^ j) (e + 9 ^ j * v) (S + row.getD v 0) r) v x = some y →
        y <:+ x := by
      intro v x y hxy
      simp only at hxy
      cases hc : (S + row.getD v 0) &&& topOf R != 0
      · rw [hc] at hxy; exact dfsS_suffix _ _ _ _ _ x y hxy
      · rw [hc] at hxy; simp only [Bool.cond_true, Option.some.injEq] at hxy; subst hxy
        exact List.suffix_refl _
    obtain ⟨x, hx, y, hy⟩ := foldl_bind_step hsuf _ r out h (u j) (List.mem_range.mpr (hu j))
    have hrow : row.getD (u j) 0 = tabOf R j (u j) := by
      simpa using hrows 0 (by simp) (u j) (hu j)
    rw [hrow, hS, ← packB_succ,
      packB_land _ R u (j + 1) fun a ha => by
        have := (cntA_mono a u (show j + 1 ≤ n by omega)).trans (hc a ha); omega] at hy
    simp only [bne_self_eq_false, Bool.cond_false] at hy
    refine hx.subset (ih (j + 1) (e + 9 ^ j * u j) _ x y (by omega) (fun k hk v hv' => ?_)
      (by rw [sum_range_succ, he]) rfl (by rw [pow_succ, mul_comm]; exact hy))
    have := hrows (k + 1) (by simp; omega) v hv'
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

/-- **Candidate checker, candidates in search order.** -/
theorem candS (n s : ℕ) (hs : s ≤ 3) (hn : 1 ≤ n) (R : List ℕ) (rows : List (List ℕ))
    (TOP S0 : ℕ) (Ls : List (List ℕ))
    (hrows : rows.length = n ∧ ∀ k < n, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R k v)
    (hTOP : TOP = topOf R) (hS0 : S0 = rootB (3 - s) R)
    (hb : ∀ v < 9, branchS TOP rows S0 v (Ls.getD v []) = true) :
    ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - s ≤ hammingDist u (dec n a)) → enc u ∈ Ls.flatten := by
  intro u hu
  have hc : ∀ a ∈ R, cntA a (seq u) n ≤ s := by
    intro a ha
    have h1 := card_agree u (dec n a)
    have h2 := hu a ha
    rw [cntA_eq_sum]
    have : ∀ i ∈ range n, (if dgt9 a i = seq u i then 1 else 0) =
        (if seq (dec n a) i = seq u i then 1 else 0) := by
      intro i hi
      simp only [seq, show i < n from mem_range.mp hi, dite_true, dec]
    rw [sum_congr rfl this]
    omega
  obtain ⟨row0, rows', hr⟩ : ∃ row0 rows', rows = row0 :: rows' := by
    cases rows with
    | nil => simp at hrows; omega
    | cons a l => exact ⟨a, l, rfl⟩
  subst hr
  set v := seq u 0 with hv
  have hv9 : v < 9 := seq_lt u 0
  have h := hb v hv9
  simp only [branchS, List.headD_cons, List.tail_cons, Bool.or_eq_true] at h
  have hrow : row0.getD v 0 = tabOf R 0 v := by simpa using hrows.2 0 hn v hv9
  have hS1 : S0 + row0.getD v 0 = packB (3 - s) R (seq u) 1 := by
    rw [hrow, hS0, ← packB_zero (3 - s) R (seq u), hv, packB_succ]
  rw [hS1, hTOP, packB_land _ R (seq u) 1 fun a ha => by
    have := (cntA_mono a (seq u) hn).trans (hc a ha); omega] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at h
  have hd : ∃ out, dfsS (topOf R) rows' (9 ^ 1) (∑ i ∈ range 1, 9 ^ i * seq u i)
      (packB (3 - s) R (seq u) 1) (Ls.getD v []) = some out := by
    revert h
    simp only [pow_one, sum_range_one, pow_zero, one_mul, ← hv]
    cases dfsS (topOf R) rows' 9 v (packB (3 - s) R (seq u) 1) (Ls.getD v []) with
    | none => simp [doneS]
    | some out => exact fun _ => ⟨out, rfl⟩
  obtain ⟨out, hout⟩ := hd
  have hlen : rows'.length + 1 = n := by simpa using hrows.1
  have htab : ∀ k < rows'.length, ∀ w < 9, (rows'.getD k []).getD w 0 = tabOf R (1 + k) w := by
    intro k hk w hw
    have := hrows.2 (k + 1) (by omega) w hw
    simpa [add_comm] using this
  have hmem := dfsS_spec n s hs R (seq u) (seq_lt u) hc rows' 1 _ _ (Ls.getD v []) out
    (by omega) htab rfl rfl hout
  rw [enc_eq_sum]
  refine List.mem_flatten.mpr ⟨Ls.getD v [], ?_, hmem⟩
  by_cases hl : v < Ls.length
  · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega)] at hmem; simp at hmem

/-- The search order: digit 0 first. -/
def skey (n e : ℕ) : ℕ := (List.range n).foldl (fun acc j => 9 * acc + dgt9 e j) 0

end MdsQ9.Chain
