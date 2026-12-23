/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Layers

/-!
# The forced union step (stage 5b, part 1)

If a code `X` of length `n` has exactly as many candidates as a one-step extension needs
(`9^(t+1) − 9^t`), every extension `Y` uses all of them: the prefixes `prefN Y` lie among the
candidates (`prefN_sub`) and there are that many of them (`card_prefN`). This replaces the search
of `union_solsC` for the classes `n08k4-03` and `n08k4-06` of K7.3 (STUFE5A §4.2).

`jn` writes a long number literal as chunks of `2^14` bits (least significant first), joined
pairwise in a balanced way. The elaborator parses a long literal in quadratic time; the chunks
keep the generated modules of `t = 7` fast to elaborate. Only the value matters: every claim
about such a number is checked by the kernel on the value.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- One pass of `jn`: neighbours of width `B` joined. -/
def jnPair (B : ℕ) : List ℕ → List ℕ
  | a :: b :: r => (a + 2 ^ B * b) :: jnPair B r
  | r => r

/-- `jn` with fuel `f` and chunk width `B`. -/
def jnAux : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | _, _, [a] => a
  | 0, _, a :: _ => a
  | f + 1, B, l => jnAux f (2 * B) (jnPair B l)

/-- The number with the chunks `l` of `2^14` bits, least significant first. -/
def jn (l : List ℕ) : ℕ := jnAux 40 16384 l

/-! ### Packed lists

Long word lists and search records are written as one number each and unpacked by the kernel:
a list literal costs the elaborator far more than a number literal (STUFE5B1 §2). -/

/-- The `k` numbers of `B` bits of `P`, least significant first. -/
def unpackL (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, P => P % 2 ^ B :: unpackL B k (P >>> B)

@[simp] theorem length_unpackL (B : ℕ) : ∀ k P, (unpackL B k P).length = k := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih => intro P; simp [unpackL, ih]

/-- The first `k` pairs of a flat list `j₁, v₁, j₂, v₂, …`. -/
def pairsOf : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, l => (l.headD 0, l.tail.headD 0) :: pairsOf k l.tail.tail

/-- `r` search records from a flat list: per record `k` pairs `j, v`, the number `c` of
children and the `c` children. -/
def recsOf (k : ℕ) : ℕ → List ℕ → List ECRec
  | 0, _ => []
  | r + 1, l => (pairsOf k l, (l.drop (2 * k + 1)).take (l.getD (2 * k) 0)) ::
      recsOf k r (l.drop (2 * k + 1 + l.getD (2 * k) 0))

/-! ### Codes by conflict masks

`IsCode` of a long word list without a check per pair: with the column sets `Ts` all `k`-subsets
of the columns (`List.sublistsLen`), word `u` is in conflict (agreement in `k` columns) only with
itself. -/

theorem agr_le_filter (n a b : ℕ) :
    agr n a b ≤ ((List.range n).filter fun j => dgt9 a j = dgt9 b j).length := by
  rw [agr_eq, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← List.toFinset_range]
  have := List.toFinset_card_le (List.filter (fun j => decide (dgt9 a j = dgt9 b j)) (List.range n))
  simpa [List.toFinset_filter] using this

theorem confMask_sublists_true {n k N : ℕ} {L : List ℕ} (hN : L.length = N) {u v : ℕ}
    (hv : v < N) (hk : k ≤ agr n (L.getD u 0) (L.getD v 0)) :
    (confMask (mkMasks n L) (2 ^ N - 1) (L.getD u 0)
      (List.sublistsLen k (List.range n))).testBit v = true := by
  set a := L.getD u 0
  set b := L.getD v 0
  set A := (List.range n).filter fun j => dgt9 a j = dgt9 b j
  have hA : k ≤ A.length := hk.trans (agr_le_filter n a b)
  rw [confMask_testBit]
  refine ⟨A.take k, List.mem_sublistsLen.2 ⟨(List.take_sublist _ _).trans List.filter_sublist,
    by simp [hA]⟩, ?_⟩
  have hTA : ∀ j ∈ A.take k, j < n ∧ dgt9 a j = dgt9 b j := by
    intro j hj
    have := List.mem_filter.1 (List.mem_of_mem_take hj)
    exact ⟨List.mem_range.1 this.1, by simpa using this.2⟩
  rw [patMask_mkMasks_testBit hN]
  · refine ⟨hv, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact (hTA j hj).2.symm
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact ⟨(hTA j hj).1, Nat.mod_lt _ (by norm_num)⟩

/-- Word `u0 + i` of the list is in conflict exactly with itself. -/
def confSelf (M : List (List ℕ)) (full : ℕ) (Ts : List (List ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, a :: L => confMask M full a Ts == 2 ^ u && confSelf M full Ts (u + 1) L

theorem confSelf_spec {M : List (List ℕ)} {full : ℕ} {Ts : List (List ℕ)} :
    ∀ (L : List ℕ) (u0 : ℕ), confSelf M full Ts u0 L = true →
      ∀ i < L.length, confMask M full (L.getD i 0) Ts = 2 ^ (u0 + i) := by
  intro L
  induction L with
  | nil => intro u0 _ i hi; simp at hi
  | cons a L ih =>
    intro u0 h i hi
    simp only [confSelf, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (u0 + 1) h.2 i (by simpa using hi)
      simpa [show u0 + (i + 1) = u0 + 1 + i by ring] using this

/-- **A code by conflict masks**: if every word of `L` is in conflict only with itself for the
`k`-subsets of the `n` columns, any two words agree in fewer than `k` coordinates. -/
theorem pairwise_of_confSelf {n k d : ℕ} (hd : d + k = n + 1) {L : List ℕ} {M : List (List ℕ)}
    (hM : M = mkMasks n L)
    (h : confSelf M (2 ^ L.length - 1) (List.sublistsLen k (List.range n)) 0 L = true) :
    L.Pairwise fun a b => agr n a b + d ≤ n := by
  subst hM
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hc := confSelf_spec L 0 h i hi
  rw [zero_add] at hc
  by_contra hlt
  have hk : k ≤ agr n (L.getD i 0) (L.getD j 0) := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; omega
  have := confMask_sublists_true rfl hj hk
  rw [hc, Nat.testBit_two_pow] at this
  have : i = j := by simpa using this
  omega

/-! ### Long lists checked block by block -/

/-- `ascChk κ m L m'`: the keys `κ a` along `L` are strictly increasing, the first is `≥ m`, and
`m'` is the last key plus one (`m' = m` for the empty list). -/
def ascChk (κ : ℕ → ℕ) : ℕ → List ℕ → ℕ → Bool
  | m, [], m' => decide (m = m')
  | m, a :: L, m' => decide (m ≤ κ a) && ascChk κ (κ a + 1) L m'

theorem ascChk_ge {κ : ℕ → ℕ} : ∀ {m m' : ℕ} {L : List ℕ}, ascChk κ m L m' = true →
    ∀ b ∈ L, m ≤ κ b
  | _, _, [], _, b, hb => by simp at hb
  | m, m', a :: L, h, b, hb => by
    simp only [ascChk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · have := ascChk_ge h.2 b hb
      omega

theorem nodup_of_ascChk {κ : ℕ → ℕ} : ∀ {m m' : ℕ} {L : List ℕ}, ascChk κ m L m' = true → L.Nodup
  | _, _, [], _ => List.nodup_nil
  | m, m', a :: L, h => by
    simp only [ascChk, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_ascChk h.2⟩
    have := ascChk_ge h.2 a ha
    omega

theorem ascChk_append {κ : ℕ → ℕ} : ∀ {m m' m'' : ℕ} {A B : List ℕ}, ascChk κ m A m' = true →
    ascChk κ m' B m'' = true → ascChk κ m (A ++ B) m'' = true
  | m, m', m'', [], B, hA, hB => by
    simp only [ascChk, decide_eq_true_eq] at hA
    subst hA
    simpa using hB
  | m, m', m'', a :: A, B, hA, hB => by
    simp only [ascChk, Bool.and_eq_true, decide_eq_true_eq] at hA
    simp only [List.cons_append, ascChk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hA.1, ascChk_append hA.2 hB⟩

theorem ascChk_nil (κ : ℕ → ℕ) (m : ℕ) : ascChk κ m [] m = true := by simp [ascChk]

theorem all_append_of {f : ℕ → Bool} {A B : List ℕ} (hA : A.all f = true) (hB : B.all f = true) :
    (A ++ B).all f = true := by
  rw [List.all_append, hA, hB]
  rfl

/-- Packed words checked block by block (`packChk` shifts the whole number once per word). -/
theorem packChk_append {B P : ℕ} {L1 L2 : List ℕ}
    (h1 : packChk B (P % 2 ^ (B * L1.length)) L1 = true)
    (h2 : packChk B (P >>> (B * L1.length)) L2 = true) : packChk B P (L1 ++ L2) = true := by
  induction L1 generalizing P with
  | nil => simpa using h2
  | cons a L ih =>
    simp only [List.length_cons, packChk, Bool.and_eq_true, beq_iff_eq] at h1
    simp only [List.cons_append, packChk, Bool.and_eq_true, beq_iff_eq]
    have hp : 2 ^ (B * (L.length + 1)) = 2 ^ B * 2 ^ (B * L.length) := by
      rw [← pow_add]; ring_nf
    rw [hp] at h1
    refine ⟨?_, ih ?_ ?_⟩
    · rw [← h1.1, Nat.mod_mul_right_mod]
    · rw [Nat.shiftRight_eq_div_pow, Nat.mod_mul_right_div_self] at h1
      rw [Nat.shiftRight_eq_div_pow]
      exact h1.2
    · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      rw [Nat.shiftRight_eq_div_pow, List.length_cons,
        show B * (L.length + 1) = B + B * L.length by ring] at h2
      exact h2

/-- `filterBits` block by block: the bits of `m` past the first block select from the second. -/
theorem filterBits_append_of {m : ℕ} {L1 L2 W1 W2 : List ℕ} (h1 : filterBits m L1 = W1)
    (h2 : filterBits (m >>> L1.length) L2 = W2) : filterBits m (L1 ++ L2) = W1 ++ W2 := by
  subst h1 h2
  induction L1 generalizing m with
  | nil => simp [filterBits]
  | cons a L ih =>
    have hs : m >>> (a :: L).length = (m / 2) >>> L.length := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        List.length_cons, pow_succ, mul_comm]
    rw [hs]
    simp only [List.cons_append, filterBits]
    split_ifs <;> simp [ih]

/-- **The forced union step.** -/
theorem prefN_forced {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L)
    (hlen : L.length = 9 ^ (t + 1) - 9 ^ t) : prefN Y = ofList n L := by
  have hsub := prefN_sub hY hsh hcand
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_prefN hY htn, ← hlen]
  exact card_ofList_le n L

end MdsQ9.Chain
