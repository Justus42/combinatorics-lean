/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.CandS

/-!
# The candidate checker with 4-bit counters (stage 4, part 2)

`CandS.lean` packs one 3-bit counter per word of `R` (start value `3 − s`, a branch is cut once a
field reaches 4), so it allows thresholds `s ≤ 3`. The count of K6 needs `s = 4` (candidates of
the `(9, 9⁴, 6)` codes: agreement at most 4). Here the fields have 4 bits: start value `7 − s`,
a branch is cut once a field reaches 8 (`top16`), i.e. at `s + 1` agreements. The search itself
is `dfsS` of `CandS.lean`, run on the tables `tab16`.

The searches are split by a prefix of digits, one declaration per branch (kernel memory):
`cand16` by the first two digits (branch `(v, w)` against its own sublist `Ls[9 v + w]`,
`branch2`; the candidates of the `(8, 9³, 6)` codes, about 10⁵ nodes), `cand16_3` by the first
three (branch `(v, w, x)` against `Ls[v][9 w + x]`, `branch3`; the count of the `(9, 9⁴, 6)`
codes, about half a million nodes), `cand16_4` by the first four (branch `(v, w, x, y)` against
`Ls[v][w][9 x + y]`, `branch4`; the count of the `(9, 9⁵, 5)` codes, two to three million nodes
per code and 59 049 counters per table entry, STUFE5A §2).
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- Table entry: `∑ i, 16^i [digit j of word i of R = v]`. -/
def tab16 : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: R, j, v => (if dgt9 a j = v then 1 else 0) + 16 * tab16 R j v

/-- Tables of a concatenation, so that a table can be checked block by block. -/
theorem tab16_append (R1 R2 : List ℕ) (j v : ℕ) :
    tab16 (R1 ++ R2) j v = tab16 R1 j v + 16 ^ R1.length * tab16 R2 j v := by
  induction R1 with
  | nil => simp [tab16]
  | cons a R ih => simp only [List.cons_append, tab16, ih, List.length_cons, pow_succ]; ring

/-- `∑ i, 16^i · 8`: the top bit of every field. -/
def top16 : List ℕ → ℕ
  | [] => 0
  | _ :: R => 8 + 16 * top16 R

theorem top16_append (R1 R2 : List ℕ) : top16 (R1 ++ R2) = top16 R1 + 16 ^ R1.length * top16 R2 := by
  induction R1 with
  | nil => simp [top16]
  | cons a R ih => simp only [List.cons_append, top16, ih, List.length_cons, pow_succ]; ring

/-- `∑ i, 16^i · b`, the counters at the root with start value `b`. -/
def root16 (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: R => b + 16 * root16 b R

theorem root16_append (b : ℕ) (R1 R2 : List ℕ) :
    root16 b (R1 ++ R2) = root16 b R1 + 16 ^ R1.length * root16 b R2 := by
  induction R1 with
  | nil => simp [root16]
  | cons a R ih => simp only [List.cons_append, root16, ih, List.length_cons, pow_succ]; ring

/-- The packed counters after `j` coordinates, start value `b`. -/
def pack16 (b : ℕ) : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], _, _ => 0
  | a :: R, u, j => (b + cntA a u j) + 16 * pack16 b R u j

theorem pack16_succ (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) :
    pack16 b R u (j + 1) = pack16 b R u j + tab16 R j (u j) := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [pack16, cntA, tab16, ih]; ring

theorem pack16_zero (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) : pack16 b R u 0 = root16 b R := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [pack16, cntA, root16, ih, add_zero]

theorem land_split16 (x y c z : ℕ) (hx : x < 16) (hc : c < 16) :
    (x + 16 * y) &&& (c + 16 * z) = (x &&& c) + 16 * (y &&& z) := by
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hxc : x &&& c < 2 ^ 4 := Nat.and_lt_two_pow _ (by omega)
  rw [h16, add_comm x, add_comm c, add_comm (x &&& c)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ hxc]
  split_ifs <;> rw [Nat.testBit_land]

theorem pack16_land (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) (h : ∀ a ∈ R, b + cntA a u j ≤ 7) :
    pack16 b R u j &&& top16 R = 0 := by
  induction R with
  | nil => simp [pack16, top16]
  | cons a R ih =>
    have ha := h a List.mem_cons_self
    rw [pack16, top16, land_split16 _ _ _ _ (by omega) (by omega),
      ih fun c hc => h c (List.mem_cons_of_mem a hc)]
    have : ∀ x < 8, x &&& 8 = 0 := by decide
    rw [this _ (by omega)]

theorem dfsS_spec16 (n s : ℕ) (hs : s ≤ 7) (R : List ℕ) (u : ℕ → ℕ) (hu : ∀ j, u j < 9)
    (hc : ∀ a ∈ R, cntA a u n ≤ s) :
    ∀ (rows : List (List ℕ)) (j e S : ℕ) (r out : List ℕ), rows.length + j = n →
      (∀ k < rows.length, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 R (j + k) v) →
      e = ∑ i ∈ range j, 9 ^ i * u i → S = pack16 (7 - s) R u j →
      dfsS (top16 R) rows (9 ^ j) e S r = some out → (∑ i ∈ range n, 9 ^ i * u i) ∈ r := by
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
    have hsuf : ∀ v x y, (fun v r => bif (S + row.getD v 0) &&& top16 R != 0 then some r
        else dfsS (top16 R) rows (9 * 9 ^ j) (e + 9 ^ j * v) (S + row.getD v 0) r) v x = some y →
        y <:+ x := by
      intro v x y hxy
      simp only at hxy
      cases hc : (S + row.getD v 0) &&& top16 R != 0
      · rw [hc] at hxy; exact dfsS_suffix _ _ _ _ _ x y hxy
      · rw [hc] at hxy; simp only [Bool.cond_true, Option.some.injEq] at hxy; subst hxy
        exact List.suffix_refl _
    obtain ⟨x, hx, y, hy⟩ := foldl_bind_step hsuf _ r out h (u j) (List.mem_range.mpr (hu j))
    have hrow : row.getD (u j) 0 = tab16 R j (u j) := by
      simpa using hrows 0 (by simp) (u j) (hu j)
    rw [hrow, hS, ← pack16_succ,
      pack16_land _ R u (j + 1) fun a ha => by
        have := (cntA_mono a u (show j + 1 ≤ n by omega)).trans (hc a ha); omega] at hy
    simp only [bne_self_eq_false, Bool.cond_false] at hy
    refine hx.subset (ih (j + 1) (e + 9 ^ j * u j) _ x y (by omega) (fun k hk v hv' => ?_)
      (by rw [sum_range_succ, he]) rfl (by rw [pow_succ, mul_comm]; exact hy))
    have := hrows (k + 1) (by simp; omega) v hv'
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

/-- Branch `(v, w)` of the first two digits, checked against the sublist `r`. -/
def branch2 (TOP : ℕ) (rows : List (List ℕ)) (S0 v w : ℕ) (r : List ℕ) : Bool :=
  (S0 + (rows.headD []).getD v 0) &&& TOP != 0 ||
    (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0) &&& TOP != 0 ||
    doneS (dfsS TOP rows.tail.tail 81 (v + 9 * w)
      (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0) r)

/-- **Candidate checker, 4-bit counters, split by the first two digits.** -/
theorem cand16 (n s : ℕ) (hs : s ≤ 7) (hn : 2 ≤ n) (R : List ℕ) (rows : List (List ℕ))
    (TOP S0 : ℕ) (Ls : List (List ℕ))
    (hrows : rows.length = n ∧ ∀ k < n, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 R k v)
    (hTOP : TOP = top16 R) (hS0 : S0 = root16 (7 - s) R)
    (hb : ∀ v < 9, ∀ w < 9, branch2 TOP rows S0 v w (Ls.getD (9 * v + w) []) = true) :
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
  obtain ⟨row0, row1, rows', hr⟩ : ∃ row0 row1 rows', rows = row0 :: row1 :: rows' := by
    match rows, hrows with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
  subst hr
  set v := seq u 0 with hv
  set w := seq u 1 with hw
  have hv9 : v < 9 := seq_lt u 0
  have hw9 : w < 9 := seq_lt u 1
  have h := hb v hv9 w hw9
  simp only [branch2, List.headD_cons, List.tail_cons, Bool.or_eq_true] at h
  have hrow0 : row0.getD v 0 = tab16 R 0 v := by simpa using hrows.2 0 (by omega) v hv9
  have hrow1 : row1.getD w 0 = tab16 R 1 w := by simpa using hrows.2 1 (by omega) w hw9
  have hland : ∀ j ≤ n, pack16 (7 - s) R (seq u) j &&& top16 R = 0 := fun j hj =>
    pack16_land _ R (seq u) j fun a ha => by
      have := (cntA_mono a (seq u) hj).trans (hc a ha); omega
  have hS1 : S0 + row0.getD v 0 = pack16 (7 - s) R (seq u) 1 := by
    rw [hrow0, hS0, ← pack16_zero (7 - s) R (seq u), hv, pack16_succ]
  have hS2 : S0 + row0.getD v 0 + row1.getD w 0 = pack16 (7 - s) R (seq u) 2 := by
    rw [hS1, hrow1, hw, pack16_succ _ _ _ 1]
  rw [hS2, hS1, hTOP, hland 1 (by omega), hland 2 hn] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at h
  have hd : ∃ out, dfsS (top16 R) rows' (9 ^ 2) (∑ i ∈ range 2, 9 ^ i * seq u i)
      (pack16 (7 - s) R (seq u) 2) (Ls.getD (9 * v + w) []) = some out := by
    revert h
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, one_mul, zero_add, ← hv, ← hw,
      show (9 : ℕ) ^ 2 = 81 by norm_num]
    cases dfsS (top16 R) rows' 81 (v + 9 * w) (pack16 (7 - s) R (seq u) 2)
        (Ls.getD (9 * v + w) []) with
    | none => simp [doneS]
    | some out => exact fun _ => ⟨out, rfl⟩
  obtain ⟨out, hout⟩ := hd
  have hlen : rows'.length + 2 = n := by simpa using hrows.1
  have htab : ∀ k < rows'.length, ∀ x < 9, (rows'.getD k []).getD x 0 = tab16 R (2 + k) x := by
    intro k hk x hx
    have := hrows.2 (k + 2) (by omega) x hx
    simpa [add_comm] using this
  have hmem := dfsS_spec16 n s hs R (seq u) (seq_lt u) hc rows' 2 _ _ (Ls.getD (9 * v + w) []) out
    (by omega) htab rfl rfl hout
  rw [enc_eq_sum]
  refine List.mem_flatten.mpr ⟨Ls.getD (9 * v + w) [], ?_, hmem⟩
  by_cases hl : 9 * v + w < Ls.length
  · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega)] at hmem; simp at hmem

/-- Branch `(v, w, x)` of the first three digits, checked against the sublist `r`. -/
def branch3 (TOP : ℕ) (rows : List (List ℕ)) (S0 v w x : ℕ) (r : List ℕ) : Bool :=
  (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0 +
      (rows.tail.tail.headD []).getD x 0) &&& TOP != 0 ||
    doneS (dfsS TOP rows.tail.tail.tail 729 (v + 9 * w + 81 * x)
      (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0 +
        (rows.tail.tail.headD []).getD x 0) r)

/-- **Candidate checker, 4-bit counters, split by the first three digits.** -/
theorem cand16_3 (n s : ℕ) (hs : s ≤ 7) (hn : 3 ≤ n) (R : List ℕ) (rows : List (List ℕ))
    (TOP S0 : ℕ) (Ls : List (List (List ℕ)))
    (hrows : rows.length = n ∧ ∀ k < n, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 R k v)
    (hTOP : TOP = top16 R) (hS0 : S0 = root16 (7 - s) R)
    (hb : ∀ v < 9, ∀ w < 9, ∀ x < 9,
      branch3 TOP rows S0 v w x ((Ls.getD v []).getD (9 * w + x) []) = true) :
    ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - s ≤ hammingDist u (dec n a)) → enc u ∈ Ls.flatten.flatten := by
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
  obtain ⟨row0, row1, row2, rows', hr⟩ : ∃ row0 row1 row2 rows', rows = row0 :: row1 :: row2 :: rows' := by
    match rows, hrows with
    | a :: b :: c :: l, _ => exact ⟨a, b, c, l, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
    | [_, _], h => simp at h; omega
  subst hr
  set v := seq u 0 with hv
  set w := seq u 1 with hw
  set x := seq u 2 with hx
  have hv9 : v < 9 := seq_lt u 0
  have hw9 : w < 9 := seq_lt u 1
  have hx9 : x < 9 := seq_lt u 2
  have h := hb v hv9 w hw9 x hx9
  simp only [branch3, List.headD_cons, List.tail_cons, Bool.or_eq_true] at h
  have hrow0 : row0.getD v 0 = tab16 R 0 v := by simpa using hrows.2 0 (by omega) v hv9
  have hrow1 : row1.getD w 0 = tab16 R 1 w := by simpa using hrows.2 1 (by omega) w hw9
  have hrow2 : row2.getD x 0 = tab16 R 2 x := by simpa using hrows.2 2 (by omega) x hx9
  have hS3 : S0 + row0.getD v 0 + row1.getD w 0 + row2.getD x 0 = pack16 (7 - s) R (seq u) 3 := by
    rw [hrow0, hrow1, hrow2, hS0, ← pack16_zero (7 - s) R (seq u), hv, hw, hx,
      pack16_succ _ _ _ 2, pack16_succ _ _ _ 1, pack16_succ _ _ _ 0]
  have hland : pack16 (7 - s) R (seq u) 3 &&& top16 R = 0 :=
    pack16_land _ R (seq u) 3 fun a ha => by
      have := (cntA_mono a (seq u) hn).trans (hc a ha); omega
  rw [hS3, hTOP, hland] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at h
  have hd : ∃ out, dfsS (top16 R) rows' (9 ^ 3) (∑ i ∈ range 3, 9 ^ i * seq u i)
      (pack16 (7 - s) R (seq u) 3) ((Ls.getD v []).getD (9 * w + x) []) = some out := by
    revert h
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, one_mul, zero_add, ← hv, ← hw,
      ← hx, show (9 : ℕ) ^ 3 = 729 by norm_num, show (9 : ℕ) ^ 2 = 81 by norm_num]
    rw [show v + 9 * w + 81 * x = v + 9 * w + x * 81 by ring]
    cases dfsS (top16 R) rows' 729 (v + 9 * w + x * 81) (pack16 (7 - s) R (seq u) 3)
        ((Ls.getD v []).getD (9 * w + x) []) with
    | none => simp [doneS]
    | some out => exact fun _ => ⟨out, rfl⟩
  obtain ⟨out, hout⟩ := hd
  have hlen : rows'.length + 3 = n := by simpa using hrows.1
  have htab : ∀ k < rows'.length, ∀ y < 9, (rows'.getD k []).getD y 0 = tab16 R (3 + k) y := by
    intro k hk y hy
    have := hrows.2 (k + 3) (by omega) y hy
    simpa [add_comm] using this
  have hmem := dfsS_spec16 n s hs R (seq u) (seq_lt u) hc rows' 3 _ _
    ((Ls.getD v []).getD (9 * w + x) []) out (by omega) htab rfl rfl hout
  rw [enc_eq_sum]
  refine List.mem_flatten.mpr ⟨(Ls.getD v []).getD (9 * w + x) [], ?_, hmem⟩
  by_cases hl : v < Ls.length
  · by_cases hl2 : 9 * w + x < (Ls.getD v []).length
    · rw [List.getD_eq_getElem _ _ hl2]
      refine List.mem_flatten.mpr ⟨Ls.getD v [], ?_, List.getElem_mem _⟩
      rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · rw [List.getD_eq_default _ _ (by omega)] at hmem; simp at hmem
  · rw [List.getD_eq_default Ls _ (by omega)] at hmem; simp at hmem


theorem getD_subset_flatten {α : Type} (L : List (List α)) (i : ℕ) : L.getD i [] ⊆ L.flatten := by
  intro e he
  by_cases h : i < L.length
  · rw [List.getD_eq_getElem _ _ h] at he
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem h, he⟩
  · rw [List.getD_eq_default _ _ (by omega)] at he; simp at he

theorem length_flatten3 {α : Type} (Ls : List (List (List (List α)))) :
    Ls.flatten.flatten.flatten.length =
      (Ls.map fun a => (a.map fun b => (b.map List.length).sum).sum).sum := by
  simp [List.length_flatten, List.map_flatten, List.sum_flatten, Function.comp_def]

/-- Branch `(v, w, x, y)` of the first four digits, checked against the sublist `r`. -/
def branch4 (TOP : ℕ) (rows : List (List ℕ)) (S0 v w x y : ℕ) (r : List ℕ) : Bool :=
  (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0 +
      (rows.tail.tail.headD []).getD x 0 + (rows.tail.tail.tail.headD []).getD y 0) &&& TOP != 0 ||
    doneS (dfsS TOP rows.tail.tail.tail.tail 6561 (v + 9 * w + 81 * x + 729 * y)
      (S0 + (rows.headD []).getD v 0 + (rows.tail.headD []).getD w 0 +
        (rows.tail.tail.headD []).getD x 0 + (rows.tail.tail.tail.headD []).getD y 0) r)

/-- **Candidate checker, 4-bit counters, split by the first four digits.** -/
theorem cand16_4 (n s : ℕ) (hs : s ≤ 7) (hn : 4 ≤ n) (R : List ℕ) (rows : List (List ℕ))
    (TOP S0 : ℕ) (Ls : List (List (List (List ℕ))))
    (hrows : rows.length = n ∧ ∀ k < n, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 R k v)
    (hTOP : TOP = top16 R) (hS0 : S0 = root16 (7 - s) R)
    (hb : ∀ v < 9, ∀ w < 9, ∀ x < 9, ∀ y < 9,
      branch4 TOP rows S0 v w x y (((Ls.getD v []).getD w []).getD (9 * x + y) []) = true) :
    ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - s ≤ hammingDist u (dec n a)) →
      enc u ∈ Ls.flatten.flatten.flatten := by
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
  obtain ⟨row0, row1, row2, row3, rows', hr⟩ :
      ∃ row0 row1 row2 row3 rows', rows = row0 :: row1 :: row2 :: row3 :: rows' := by
    match rows, hrows with
    | a :: b :: c :: d :: l, _ => exact ⟨a, b, c, d, l, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
    | [_, _], h => simp at h; omega
    | [_, _, _], h => simp at h; omega
  subst hr
  set v := seq u 0 with hv
  set w := seq u 1 with hw
  set x := seq u 2 with hx
  set y := seq u 3 with hy
  have hv9 : v < 9 := seq_lt u 0
  have hw9 : w < 9 := seq_lt u 1
  have hx9 : x < 9 := seq_lt u 2
  have hy9 : y < 9 := seq_lt u 3
  have h := hb v hv9 w hw9 x hx9 y hy9
  simp only [branch4, List.headD_cons, List.tail_cons, Bool.or_eq_true] at h
  have hrow0 : row0.getD v 0 = tab16 R 0 v := by simpa using hrows.2 0 (by omega) v hv9
  have hrow1 : row1.getD w 0 = tab16 R 1 w := by simpa using hrows.2 1 (by omega) w hw9
  have hrow2 : row2.getD x 0 = tab16 R 2 x := by simpa using hrows.2 2 (by omega) x hx9
  have hrow3 : row3.getD y 0 = tab16 R 3 y := by simpa using hrows.2 3 (by omega) y hy9
  have hS4 : S0 + row0.getD v 0 + row1.getD w 0 + row2.getD x 0 + row3.getD y 0 =
      pack16 (7 - s) R (seq u) 4 := by
    rw [hrow0, hrow1, hrow2, hrow3, hS0, ← pack16_zero (7 - s) R (seq u), hv, hw, hx, hy,
      pack16_succ _ _ _ 3, pack16_succ _ _ _ 2, pack16_succ _ _ _ 1, pack16_succ _ _ _ 0]
  have hland : pack16 (7 - s) R (seq u) 4 &&& top16 R = 0 :=
    pack16_land _ R (seq u) 4 fun a ha => by
      have := (cntA_mono a (seq u) hn).trans (hc a ha); omega
  rw [hS4, hTOP, hland] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at h
  have hd : ∃ out, dfsS (top16 R) rows' (9 ^ 4) (∑ i ∈ range 4, 9 ^ i * seq u i)
      (pack16 (7 - s) R (seq u) 4) (((Ls.getD v []).getD w []).getD (9 * x + y) []) = some out := by
    revert h
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, one_mul, zero_add, ← hv, ← hw,
      ← hx, ← hy, show (9 : ℕ) ^ 4 = 6561 by norm_num, show (9 : ℕ) ^ 3 = 729 by norm_num,
      show (9 : ℕ) ^ 2 = 81 by norm_num]
    rw [show v + 9 * w + 81 * x + 729 * y = v + 9 * w + x * 81 + y * 729 by ring]
    cases dfsS (top16 R) rows' 6561 (v + 9 * w + x * 81 + y * 729) (pack16 (7 - s) R (seq u) 4)
        (((Ls.getD v []).getD w []).getD (9 * x + y) []) with
    | none => simp [doneS]
    | some out => exact fun _ => ⟨out, rfl⟩
  obtain ⟨out, hout⟩ := hd
  have hlen : rows'.length + 4 = n := by simpa using hrows.1
  have htab : ∀ k < rows'.length, ∀ z < 9, (rows'.getD k []).getD z 0 = tab16 R (4 + k) z := by
    intro k hk z hz
    have := hrows.2 (k + 4) (by omega) z hz
    simpa [add_comm] using this
  have hmem := dfsS_spec16 n s hs R (seq u) (seq_lt u) hc rows' 4 _ _
    (((Ls.getD v []).getD w []).getD (9 * x + y) []) out (by omega) htab rfl rfl hout
  rw [enc_eq_sum]
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp (getD_subset_flatten _ (9 * x + y) hmem)
  obtain ⟨m, hm, hlm⟩ := List.mem_flatten.mp (getD_subset_flatten _ w hl)
  exact List.mem_flatten.mpr ⟨l, List.mem_flatten.mpr ⟨m, getD_subset_flatten _ v hm, hlm⟩, hel⟩

end MdsQ9.Chain
