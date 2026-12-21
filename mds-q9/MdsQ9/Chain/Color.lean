/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Words

/-!
# The coloring checker (propagation)

Setting: vertices `0, …, N − 1` (candidates), vertex `v` carries the word `word v` (slot `v` of
the packed number `PW`, 32 bits a slot) and the certificate color `col v ∈ {1, …, 8}` (slot `v`
of `PG`, 4 bits a slot). Two vertices *conflict* if their words agree in at least 2 and at most 8
of 9 coordinates.

Given any `f : ℕ → Fin 9` with `f v ≠ 0` that separates conflicting vertices, the checker proves
`f v = ρ (col v)` for all `v` (`color_spec`), where `ρ k = f (rb (k − 1))` for a *rainbow* `rb` of
8 pairwise conflicting vertices with colors `1, …, 8`; `ρ` is injective on `{1, …, 8}` and misses
`0`. The certificate lists the remaining vertices in order, each with 7 earlier vertices that
conflict with it and carry the 7 other colors (the propagation); then `f v` is forced.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- Slot `v` (of `B` bits) of `P`. -/
def slotW (P B v : ℕ) : ℕ := (P >>> (B * v)) % 2 ^ B

/-- Agreements of the first `n` base-9 digits. -/
def agr : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 9 = b % 9 then 1 else 0) + agr n (a / 9) (b / 9)

/-- Conflict: agreement in 2 to 8 of the 9 coordinates. -/
def confl (a b : ℕ) : Bool := Nat.ble 2 (agr 9 a b) && Nat.ble (agr 9 a b) 8

/-- The rainbow: 8 vertices `< N` with colors `1, …, 8`, pairwise conflicting. -/
def rbChk (PW PG N : ℕ) (rb : List ℕ) : Bool :=
  rb.length == 8 && (List.range 8).all (fun a => slotW PG 4 (rb.getD a 0) == a + 1 && decide (rb.getD a 0 < N)) &&
  (List.range 8).all fun a => (List.range 8).all fun b =>
    a == b || confl (slotW PW 32 (rb.getD a 0)) (slotW PW 32 (rb.getD b 0))

/-- The vertices of the rainbow as bits. -/
def rbBits (rb : List ℕ) : ℕ := rb.foldr (fun r D => D ||| 2 ^ r) 0

/-- One propagation step: `v` is new, has a color in `1..8`, and earlier conflicting witnesses of
all other colors. -/
def colStep (PW PG N D v : ℕ) (ws : List ℕ) : Bool :=
  decide (v < N) && !D.testBit v && Nat.ble 1 (slotW PG 4 v) && Nat.ble (slotW PG 4 v) 8 &&
  ws.all (fun w => D.testBit w && confl (slotW PW 32 v) (slotW PW 32 w)) &&
  (List.range' 1 8).all fun k => k == slotW PG 4 v || ws.any fun w => slotW PG 4 w == k

/-- The propagation; at the end every vertex `< N` is colored. -/
def colChk (PW PG N : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | D, [] => D == 2 ^ N - 1
  | D, (v, ws) :: rest => colStep PW PG N D v ws && colChk PW PG N (D ||| 2 ^ v) rest

theorem agr_eq (n a b : ℕ) :
    agr n a b = ∑ i ∈ range n, (if dgt9 a i = dgt9 b i then 1 else 0) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [agr, ih, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have e : ∀ x, dgt9 (x / 9) i = dgt9 x (i + 1) := fun x => by
        unfold dgt9; rw [Nat.div_div_eq_div_mul]; congr 2; ring
      rw [e, e]
    · simp [dgt9]

/-- Agreements and Hamming distance. -/
theorem hammingDist_dec_add_agr (n a b : ℕ) : hammingDist (dec n a) (dec n b) + agr n a b = n := by
  have h := card_agree (dec n a) (dec n b)
  rw [agr_eq]
  convert h using 2
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  simp only [seq, hi', dite_true, dec]
  congr 1
  exact propext eq_comm

/-- Eight distinct nonzero symbols exhaust the nonzero symbols. -/
theorem pigeon (ρ : ℕ → Fin 9) (hinj : ∀ k ∈ Icc 1 8, ∀ k' ∈ Icc 1 8, ρ k = ρ k' → k = k')
    (h0 : ∀ k ∈ Icc 1 8, ρ k ≠ 0) (x : Fin 9) (hx : x ≠ 0) : ∃ k ∈ Icc 1 8, ρ k = x := by
  have hsub : (Icc 1 8).image ρ ⊆ univ.erase 0 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨h0 k hk, mem_univ _⟩
  have hcard : (univ.erase (0 : Fin 9)).card ≤ ((Icc 1 8).image ρ).card := by
    rw [card_image_of_injOn fun a ha b hb h => hinj a ha b hb h]
    simp
  have := eq_of_subset_of_card_le hsub hcard
  have hx' : x ∈ (Icc 1 8).image ρ := this ▸ mem_erase.mpr ⟨hx, mem_univ _⟩
  simpa using hx'

theorem mem_rbBits (rb : List ℕ) (i : ℕ) : (rbBits rb).testBit i = true ↔ i ∈ rb := by
  unfold rbBits
  induction rb with
  | nil => simp
  | cons r rb ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm, or_comm]

section Spec

variable (PW PG N : ℕ) (rb : List ℕ) (f : ℕ → Fin 9)

/-- The color map read off the rainbow. -/
def rho (k : ℕ) : Fin 9 := f (rb.getD (k - 1) 0)

variable {PW PG N rb f}

theorem rbChk_spec (h : rbChk PW PG N rb = true) :
    rb.length = 8 ∧ (∀ a < 8, slotW PG 4 (rb.getD a 0) = a + 1 ∧ rb.getD a 0 < N) ∧
      ∀ a < 8, ∀ b < 8, a ≠ b →
        confl (slotW PW 32 (rb.getD a 0)) (slotW PW 32 (rb.getD b 0)) = true := by
  simp only [rbChk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true] at h
  refine ⟨h.1.1, fun a ha => h.1.2 a ha, fun a ha b hb hab => ?_⟩
  rcases h.2 a ha b hb with h' | h'
  · exact absurd h' hab
  · exact h'

theorem rho_inj (hrb : rbChk PW PG N rb = true)
    (hconf : ∀ v < N, ∀ w < N, confl (slotW PW 32 v) (slotW PW 32 w) = true → f v ≠ f w) :
    ∀ k ∈ Icc 1 8, ∀ k' ∈ Icc 1 8, rho rb f k = rho rb f k' → k = k' := by
  intro k hk k' hk' he
  obtain ⟨_, h1, h2⟩ := rbChk_spec hrb
  simp only [mem_Icc] at hk hk'
  by_contra hne
  exact hconf _ (h1 (k - 1) (by omega)).2 _ (h1 (k' - 1) (by omega)).2
    (h2 (k - 1) (by omega) (k' - 1) (by omega) (by omega)) he

theorem rho_ne_zero (hrb : rbChk PW PG N rb = true) (hf0 : ∀ v < N, f v ≠ 0) :
    ∀ k ∈ Icc 1 8, rho rb f k ≠ 0 := by
  intro k hk
  simp only [mem_Icc] at hk
  exact hf0 _ ((rbChk_spec hrb).2.1 (k - 1) (by omega)).2

/-- The invariant of the propagation. -/
def ColInv (PG N : ℕ) (rb : List ℕ) (f : ℕ → Fin 9) (D : ℕ) : Prop := ∀ i, D.testBit i = true → i < N ∧ f i = rho rb f (slotW PG 4 i)

theorem colInv_rb (hrb : rbChk PW PG N rb = true) : ColInv PG N rb f (rbBits rb) := by
  intro i hi
  rw [mem_rbBits] at hi
  obtain ⟨hl, h1, _⟩ := rbChk_spec hrb
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
  have ha8 : a < 8 := hl ▸ ha
  have := h1 a ha8
  rw [← List.getD_eq_getElem (d := 0)] at *
  refine ⟨this.2, ?_⟩
  rw [rho, this.1, Nat.add_sub_cancel]

theorem colInv_step (hrb : rbChk PW PG N rb = true) (hf0 : ∀ v < N, f v ≠ 0)
    (hconf : ∀ v < N, ∀ w < N, confl (slotW PW 32 v) (slotW PW 32 w) = true → f v ≠ f w)
    {D v : ℕ} {ws : List ℕ} (hI : ColInv PG N rb f D) (hs : colStep PW PG N D v ws = true) :
    ColInv PG N rb f (D ||| 2 ^ v) := by
  simp only [colStep, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Nat.ble_eq, List.all_eq_true, List.mem_range', Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨hvN, _⟩, hc1⟩, hc8⟩, hws⟩, hall⟩ := hs
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact hI i hi
  refine ⟨hvN, ?_⟩
  obtain ⟨k, hk, hkx⟩ := pigeon (rho rb f) (rho_inj hrb hconf) (rho_ne_zero hrb hf0) (f v)
    (hf0 v hvN)
  have hk' := mem_Icc.mp hk
  by_cases hkc : k = slotW PG 4 v
  · rw [← hkc, hkx]
  · exfalso
    rcases hall k ⟨k - 1, by omega, by omega⟩ with h | ⟨w, hw, hwk⟩
    · exact hkc h
    · obtain ⟨hDw, hcw⟩ := hws w hw
      obtain ⟨hwN, hfw⟩ := hI w hDw
      apply hconf v hvN w hwN hcw
      rw [hfw, hwk, hkx]

/-- **Coloring checker.** -/
theorem color_spec (hrb : rbChk PW PG N rb = true) (hf0 : ∀ v < N, f v ≠ 0)
    (hconf : ∀ v < N, ∀ w < N, confl (slotW PW 32 v) (slotW PW 32 w) = true → f v ≠ f w)
    (steps : List (ℕ × List ℕ)) (h : colChk PW PG N (rbBits rb) steps = true) :
    ∀ v < N, f v = rho rb f (slotW PG 4 v) := by
  suffices ∀ D, ColInv PG N rb f D → colChk PW PG N D steps = true → ∀ v < N,
      f v = rho rb f (slotW PG 4 v) from this _ (colInv_rb hrb) h
  clear h
  induction steps with
  | nil =>
    intro D hI h v hv
    simp only [colChk, beq_iff_eq] at h
    subst h
    exact (hI v (by simp [hv])).2
  | cons st rest ih =>
    intro D hI h
    obtain ⟨v, ws⟩ := st
    simp only [colChk, Bool.and_eq_true] at h
    exact ih _ (colInv_step hrb hf0 hconf hI h.1) h.2

end Spec

end MdsQ9.Chain
