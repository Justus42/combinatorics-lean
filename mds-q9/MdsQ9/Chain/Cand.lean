/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Words

/-!
# The candidate checker (building plan §2.2, "Kandidatenmengen")

Given the word list `R` of a code `X` of length 9 and a list `L`, the checker `dfs` runs through
all words `u` of length 9 depth first and proves: every `u` that agrees with every word of `X` in
at most 2 coordinates is in `L` (`cand_of_dfs`).

Packed counters: the state holds `S = ∑ i, 8^i (1 + c_i)`, where `c_i` is the number of
coordinates so far in which `u` agrees with word `i` of `R`. Fixing the next coordinate adds the
table entry `tabOf R j v = ∑ i, 8^i [digit j of word i = v]`. A branch may be cut once some
field reaches 4 (agreement 3), which `S &&& TOP ≠ 0` detects, `TOP = ∑ i, 8^i · 4`. The kernel
does one `Nat` addition and one `Nat.land` per node (GMP), and evaluates `L.contains` at the
leaves. The tables are literals in the certificate modules, compared with `tabOf` once.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- Table entry: `∑ i, 8^i [digit j of word i of R = v]`. -/
def tabOf : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: R, j, v => (if dgt9 a j = v then 1 else 0) + 8 * tabOf R j v

/-- `∑ i, 8^i · 4`. -/
def topOf : List ℕ → ℕ
  | [] => 0
  | _ :: R => 4 + 8 * topOf R

/-- `∑ i, 8^i · 1`, the counters at the root. -/
def rootOf : List ℕ → ℕ
  | [] => 0
  | _ :: R => 1 + 8 * rootOf R

/-- Agreements of the sequence `u` with the word `a` in the coordinates `< j`. -/
def cntA (a : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cntA a u j + (if dgt9 a j = u j then 1 else 0)

/-- The packed counters after `j` coordinates. -/
def packS : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], _, _ => 0
  | a :: R, u, j => (1 + cntA a u j) + 8 * packS R u j

/-- The checker. `dfs TOP L rows p e S`: `rows` are the tables of the remaining coordinates,
`p = 9^j`, `e` the number of the prefix, `S` the packed counters. -/
def dfs (TOP : ℕ) (L : List ℕ) : List (List ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, e, _ => L.contains e
  | row :: rows, p, e, S => (List.range 9).all fun v =>
      (S + row.getD v 0) &&& TOP != 0 || dfs TOP L rows (9 * p) (e + p * v) (S + row.getD v 0)

/-- Branch `v` of a node (one declaration per branch keeps the kernel's memory small). -/
def branch (TOP : ℕ) (L : List ℕ) (rows : List (List ℕ)) (p e S v : ℕ) : Bool :=
  (S + (rows.headD []).getD v 0) &&& TOP != 0 ||
    dfs TOP L rows.tail (9 * p) (e + p * v) (S + (rows.headD []).getD v 0)

theorem dfs_of_branch {TOP : ℕ} {L : List ℕ} {rows : List (List ℕ)} {p e S : ℕ}
    (hl : rows ≠ []) (h : ∀ v < 9, branch TOP L rows p e S v = true) :
    dfs TOP L rows p e S = true := by
  cases rows with
  | nil => exact absurd rfl hl
  | cons row rows =>
    simp only [dfs, List.all_eq_true, List.mem_range]
    exact h

theorem cntA_eq_sum (a : ℕ) (u : ℕ → ℕ) (j : ℕ) :
    cntA a u j = ∑ i ∈ range j, (if dgt9 a i = u i then 1 else 0) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cntA, ih, sum_range_succ]

theorem cntA_mono (a : ℕ) (u : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) : cntA a u j ≤ cntA a u k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (by rw [cntA]; omega)
    · exact le_rfl

theorem packS_succ (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) :
    packS R u (j + 1) = packS R u j + tabOf R j (u j) := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [packS, cntA, tabOf, ih]; ring

theorem packS_zero (R : List ℕ) (u : ℕ → ℕ) : packS R u 0 = rootOf R := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [packS, cntA, rootOf, ih, add_zero]

theorem land_split (x y c z : ℕ) (hx : x < 8) (hc : c < 8) :
    (x + 8 * y) &&& (c + 8 * z) = (x &&& c) + 8 * (y &&& z) := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  have hxc : x &&& c < 2 ^ 3 := Nat.and_lt_two_pow _ (by omega)
  rw [h8, add_comm x, add_comm c, add_comm (x &&& c)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ hxc]
  split_ifs <;> rw [Nat.testBit_land]

theorem packS_land (R : List ℕ) (u : ℕ → ℕ) (j : ℕ) (h : ∀ a ∈ R, cntA a u j ≤ 2) :
    packS R u j &&& topOf R = 0 := by
  induction R with
  | nil => simp [packS, topOf]
  | cons a R ih =>
    have ha := h a List.mem_cons_self
    rw [packS, topOf, land_split _ _ _ _ (by omega) (by omega),
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]
    have : ∀ x < 4, x &&& 4 = 0 := by decide
    rw [this _ (by omega)]

theorem dfs_spec (R L : List ℕ) (u : ℕ → ℕ) (hu : ∀ j, u j < 9)
    (hc : ∀ a ∈ R, cntA a u 9 ≤ 2) :
    ∀ (rows : List (List ℕ)) (j e S : ℕ), rows.length + j = 9 →
      (∀ k < rows.length, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R (j + k) v) →
      e = ∑ i ∈ range j, 9 ^ i * u i → S = packS R u j →
      dfs (topOf R) L (rows) (9 ^ j) e S = true → (∑ i ∈ range 9, 9 ^ i * u i) ∈ L := by
  intro rows
  induction rows with
  | nil =>
    intro j e S hj _ he _ h
    simp only [List.length_nil, zero_add] at hj
    subst hj he
    simpa [dfs] using h
  | cons row rows ih =>
    intro j e S hj hrows he hS h
    simp only [List.length_cons] at hj
    simp only [dfs, List.all_eq_true, List.mem_range] at h
    have hv := h (u j) (hu j)
    have hrow : row.getD (u j) 0 = tabOf R j (u j) := by
      simpa using hrows 0 (by simp) (u j) (hu j)
    rw [hrow, hS, ← packS_succ,
      packS_land R u (j + 1) fun a ha => (cntA_mono a u (by omega)).trans (hc a ha)] at hv
    simp only [bne_self_eq_false, Bool.false_or] at hv
    refine ih (j + 1) (e + 9 ^ j * u j) _ (by omega) (fun k hk v hv' => ?_)
      (by rw [sum_range_succ, he]) rfl (by rw [pow_succ, mul_comm]; exact hv)
    have := hrows (k + 1) (by simp; omega) v hv'
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

/-- **Candidate checker.** -/
theorem cand_of_dfs (R L : List ℕ) (rows : List (List ℕ)) (TOP S0 : ℕ)
    (hrows : rows.length = 9 ∧ ∀ k < 9, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf R k v)
    (hTOP : TOP = topOf R) (hS0 : S0 = rootOf R) (hb : ∀ v < 9, branch TOP L rows 1 0 S0 v = true) :
    ∀ u : Fin 9 → Fin 9, (∀ a ∈ R, 7 ≤ hammingDist u (dec 9 a)) → enc u ∈ L := by
  have h : dfs TOP L rows 1 0 S0 = true :=
    dfs_of_branch (fun h0 => by rw [h0] at hrows; simp at hrows) hb
  intro u hu
  rw [enc_eq_sum]
  refine dfs_spec R L (seq u) (seq_lt u) (fun a ha => ?_) rows 0 0 S0 (by omega)
    (fun k hk v hv => by simpa using hrows.2 k (by omega) v hv) (by simp)
    (by rw [packS_zero, hS0]) (by rw [← hTOP]; simpa using h)
  have h1 := card_agree u (dec 9 a)
  have h2 := hu a ha
  rw [cntA_eq_sum]
  have : ∀ i ∈ range 9, (if dgt9 a i = seq u i then 1 else 0) =
      (if seq (dec 9 a) i = seq u i then 1 else 0) := by
    intro i hi
    simp only [seq, show i < 9 from mem_range.mp hi, dite_true, dec]
  rw [sum_congr rfl this]
  omega

end MdsQ9.Chain
