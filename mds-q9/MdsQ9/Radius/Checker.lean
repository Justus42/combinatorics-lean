/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Radius.Field

/-!
# A fast covering-radius checker on `Nat` primitives, with its correctness proof

Setting: a linear code `linCode H m` of length 10 over `GF(9)` whose check matrix `H` is
systematic, `H = [A | I_m]`, and a target radius `w = m - 1`.

**Reduction.** A word `x` is within distance `w` of the code iff its syndrome is the syndrome of
an error of weight `≤ w`. A syndrome with a zero coordinate is reached by the identity columns
alone (weight `≤ m - 1`). A syndrome with all coordinates nonzero is a nonzero multiple of one
whose last coordinate is `1` (*normalized*); so it suffices to reach the `8 ^ w` normalized
syndromes with all coordinates nonzero. These are numbered `i = ∑_{r < w} 8 ^ r (s_r - 1)`
(symbol numbers `s_r ∈ {1, …, 8}`).

**Certificate.** For each such `i`, in order, a number `e = ∑_{t < w} 128 ^ t d_t`, each
7-bit digit `d = 9 p + v` standing for the value `v` (symbol number) at position `p`
(`d ≥ 90` stands for nothing).

**Packed table.** `T` holds one `8 m`-bit slot per digit `d`; slot `d` holds the column
contribution `v · H_{·, p}`, row `r` in bits `8 r … 8 r + 7`: the `Z₃`-coordinates `(a, b)` of the
entry as `a + 16 b`. Adding `w ≤ 7` slots never carries out of a 4-bit field, so the syndrome of
the error is read off the sum, row by row: `(A mod 3) + 3 (B mod 3)`.

The checker `chk` evaluates this with `Nat` primitives only (`+`, `*`, `/`, `%`, `>>>`, `==`),
which the kernel computes with GMP; `covers` turns a successful check into the covering radius.
The facts about the concrete `T` and `H` (`hT`, `hId`) are finite and checked by `decide`.
-/

@[expose] public section

namespace MdsQ9

open Finset

/-! ### The checker -/

/-- Syndrome symbol of the row field at the bottom of `S`: `(A mod 3) + 3 (B mod 3)`. -/
def dig (S : ℕ) : ℕ := S % 16 % 3 + 3 * (S / 16 % 16 % 3)

/-- Slot `d` of the packed table `T` (slots of `B` bits). -/
def slot (T B d : ℕ) : ℕ := (T >>> (B * d)) % 2 ^ B

/-- Sum of the slots named by the first `n` 7-bit digits of `e`. -/
def esum (T B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, e => slot T B (e % 128) + esum T B n (e / 128)

/-- The row fields of `S` give a normalized syndrome with all coordinates nonzero and number `i`:
rows `0, …, n - 1` have symbol `(i / 8 ^ r) % 8 + 1`, row `n` has symbol `1`. -/
def good : ℕ → ℕ → ℕ → Bool
  | 0, S, i => Nat.beq (dig S) 1 && Nat.beq i 0
  | n + 1, S, i => Nat.beq (dig S) (i % 8 + 1) && good n (S / 256) (i / 8)

/-- Check a block of certificate entries for the numbers `i, i + 1, …, hi - 1`. -/
def chk (T B w n : ℕ) : ℕ → List ℕ → ℕ → Bool
  | i, [], hi => Nat.beq i hi
  | i, e :: es, hi => good n (esum T B w e) i && chk T B w n (i + 1) es hi

/-- Every number in `[lo, hi)` has a certificate entry. -/
def Cov (T B w n lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ e, good n (esum T B w e) i = true

theorem cov_of_chk {T B w n : ℕ} (lo hi : ℕ) (L : List ℕ) (h : chk T B w n lo L hi = true) :
    Cov T B w n lo hi := by
  induction L generalizing lo with
  | nil =>
    simp only [chk, Nat.beq_eq] at h
    subst h
    intro i h1 h2
    omega
  | cons e es ih =>
    simp only [chk, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact ⟨e, h3 ▸ h.1⟩
    · exact ih (lo + 1) h.2 i h3 h2

theorem cov_trans {T B w n a b c : ℕ} (h1 : Cov T B w n a b) (h2 : Cov T B w n b c) :
    Cov T B w n a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact h1 i ha hb
  · exact h2 i (by omega) hc

/-! ### Digits -/

theorem digit_extract (b : ℕ) :
    ∀ (f n : ℕ) (g : ℕ → ℕ), (∀ i < n, g i < b) → f < n →
      (∑ i ∈ range n, b ^ i * g i) / b ^ f % b = g f := by
  intro f
  induction f with
  | zero =>
    intro n g hg hf
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ', pow_zero, Nat.div_one, one_mul]
    have : ∑ i ∈ range n, b ^ (i + 1) * g (i + 1) = b * ∑ i ∈ range n, b ^ i * g (i + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0 (by omega))]
  | succ f ih =>
    intro n g hg hf
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hg 0 (by omega))
    rw [sum_range_succ', pow_zero, one_mul]
    have : ∑ i ∈ range n, b ^ (i + 1) * g (i + 1) = b * ∑ i ∈ range n, b ^ i * g (i + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (hg 0 (by omega)), zero_add]
    exact ih n (fun i => g (i + 1)) (fun i hi => hg (i + 1) (by omega)) (by omega)

theorem digits_lt (b : ℕ) :
    ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i < n, g i < b) → ∑ i ∈ range n, b ^ i * g i < b ^ n := by
  intro n
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    intro g hg
    rw [sum_range_succ, pow_succ]
    have h1 := ih g (fun i hi => hg i (by omega))
    have h2 : g n + 1 ≤ b := hg n (by omega)
    calc ∑ i ∈ range n, b ^ i * g i + b ^ n * g n < b ^ n + b ^ n * g n := by omega
      _ = b ^ n * (g n + 1) := by ring
      _ ≤ b ^ n * b := Nat.mul_le_mul_left _ h2

/-! ### What `good` says -/

theorem good_spec :
    ∀ (n S i : ℕ), good n S i = true →
      ∀ r ≤ n, dig (S / 256 ^ r) = if r = n then 1 else i / 8 ^ r % 8 + 1 := by
  intro n
  induction n with
  | zero =>
    intro S i h r hr
    simp only [good, Bool.and_eq_true, Nat.beq_eq] at h
    obtain rfl : r = 0 := by omega
    simp [h.1]
  | succ n ih =>
    intro S i h r hr
    simp only [good, Bool.and_eq_true, Nat.beq_eq] at h
    rcases r with _ | r
    · simp [h.1]
    · have := ih (S / 256) (i / 8) h.2 r (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, this, pow_succ', ← Nat.div_div_eq_div_mul]
      simp

/-! ### What `esum` computes -/

/-- Entry `(r, j)` of the check matrix, in a general position (`0` outside `j < 10`). -/
def cell (H : List (List ℕ)) (r d : ℕ) : F9 :=
  if d < 90 then mulF (hEntry H r (d / 9)) (decN (d % 9)) else 0

/-- The 4-bit field `f` of slot `d` (row `f / 2`, coordinate `f % 2`). -/
def fld (H : List (List ℕ)) (d f : ℕ) : ℕ :=
  if f % 2 = 0 then (cell H (f / 2) d).1.val else (cell H (f / 2) d).2.val

/-- The intended content of slot `d`. -/
def slotVal (H : List (List ℕ)) (m d : ℕ) : ℕ := ∑ f ∈ range (2 * m), 16 ^ f * fld H d f

/-- Digit `t` of a certificate entry. -/
def dgt (e t : ℕ) : ℕ := e / 128 ^ t % 128

theorem esum_eq (T B : ℕ) (H : List (List ℕ)) (m : ℕ)
    (hT : ∀ d < 128, slot T B d = slotVal H m d) :
    ∀ (w e : ℕ), esum T B w e = ∑ t ∈ range w, slotVal H m (dgt e t) := by
  intro w
  induction w with
  | zero => intro e; simp [esum]
  | succ w ih =>
    intro e
    rw [esum, ih, sum_range_succ', hT _ (Nat.mod_lt _ (by norm_num))]
    have : ∀ t, dgt (e / 128) t = dgt e (t + 1) := by
      intro t; simp only [dgt, pow_succ', Nat.div_div_eq_div_mul]
    simp only [this]
    rw [add_comm]
    simp [dgt]

theorem fld_le (H : List (List ℕ)) (d f : ℕ) : fld H d f ≤ 2 := by
  unfold fld
  split_ifs
  · exact Nat.le_of_lt_succ (ZMod.val_lt _)
  · exact Nat.le_of_lt_succ (ZMod.val_lt _)

/-- Sum of `w` slots, as fields. -/
theorem sum_slotVal (H : List (List ℕ)) (m w e : ℕ) :
    ∑ t ∈ range w, slotVal H m (dgt e t) =
      ∑ f ∈ range (2 * m), 16 ^ f * ∑ t ∈ range w, fld H (dgt e t) f := by
  simp only [slotVal, mul_sum]
  exact sum_comm

theorem val_sum_fst {ι : Type} (s : Finset ι) (g : ι → F9) :
    (∑ t ∈ s, g t).1.val = (∑ t ∈ s, (g t).1.val) % 3 := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp [Prod.fst_sum]

theorem val_sum_snd {ι : Type} (s : Finset ι) (g : ι → F9) :
    (∑ t ∈ s, g t).2.val = (∑ t ∈ s, (g t).2.val) % 3 := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp [Prod.snd_sum]

/-- The syndrome symbols read off `esum`. -/
theorem dig_esum (T B : ℕ) (H : List (List ℕ)) (m w : ℕ) (hw : w ≤ 7)
    (hT : ∀ d < 128, slot T B d = slotVal H m d) (e r : ℕ) (hr : r < m) :
    dig (esum T B w e / 256 ^ r) = encF (∑ t ∈ range w, cell H r (dgt e t)) := by
  rw [esum_eq T B H m hT, sum_slotVal]
  set G : ℕ → ℕ := fun f => ∑ t ∈ range w, fld H (dgt e t) f with hG
  have hGlt : ∀ f < 2 * m, G f < 16 := by
    intro f _
    calc G f ≤ ∑ t ∈ range w, 2 := sum_le_sum fun t _ => fld_le H _ f
      _ = 2 * w := by simp [mul_comm]
      _ < 16 := by omega
  have h256 : (256 : ℕ) ^ r = 16 ^ (2 * r) := by rw [pow_mul]; norm_num
  have e0 := digit_extract 16 (2 * r) (2 * m) G hGlt (by omega)
  have e1 := digit_extract 16 (2 * r + 1) (2 * m) G hGlt (by omega)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at e1
  unfold dig encF
  rw [h256, e0, e1, val_sum_fst, val_sum_snd]
  simp only [hG, fld]
  have h1 : (2 * r) % 2 = 0 := by omega
  have h2 : (2 * r + 1) % 2 = 1 := by omega
  have h3 : 2 * r / 2 = r := by omega
  have h4 : (2 * r + 1) / 2 = r := by omega
  simp [h1, h2, h3, h4]

/-! ### Semantics: syndromes and weights -/

/-- Syndrome row `r` of a word over `GF(9)`. -/
def syn (H : List (List ℕ)) (u : Fin 10 → F9) (r : ℕ) : F9 :=
  ∑ j : Fin 10, mulF (hEntry H r j) (u j)

/-- Number of nonzero coordinates. -/
def wt (u : Fin 10 → F9) : ℕ := (univ.filter fun j => u j ≠ 0).card

/-- The error described by a certificate entry. -/
def errOf (w e : ℕ) (j : Fin 10) : F9 :=
  ∑ t ∈ range w, if dgt e t / 9 = j.val then decN (dgt e t % 9) else 0

theorem syn_errOf (H : List (List ℕ)) (w e r : ℕ) :
    syn H (errOf w e) r = ∑ t ∈ range w, cell H r (dgt e t) := by
  unfold syn errOf
  simp only [mulF_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have : ∀ j : Fin 10,
      mulF (hEntry H r j) (if dgt e t / 9 = j.val then decN (dgt e t % 9) else 0) =
        (fun k : ℕ => if dgt e t / 9 = k then mulF (hEntry H r k) (decN (dgt e t % 9)) else 0)
          j.val := by
    intro j
    dsimp only
    split_ifs <;> simp [mulF_zero]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if dgt e t / 9 = k then mulF (hEntry H r k) (decN (dgt e t % 9)) else 0) 10, sum_ite_eq]
  unfold cell
  simp only [mem_range]
  by_cases h : dgt e t < 90
  · simp [h, show dgt e t / 9 < 10 by omega]
  · simp [h, show ¬ dgt e t / 9 < 10 by omega]

theorem wt_errOf (w e : ℕ) : wt (errOf w e) ≤ w := by
  unfold wt
  calc (univ.filter fun j => errOf w e j ≠ 0).card
      ≤ ((range w).image fun t => dgt e t / 9).card := by
        refine card_le_card_of_injOn (fun j : Fin 10 => j.val) ?_ ?_
        · intro j hj
          simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj
          unfold errOf at hj
          obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hj
          simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
          refine ⟨t, mem_range.mp ht, ?_⟩
          by_contra hc
          exact hne (ite_eq_right hc)
        · intro a _ b _ hab
          exact Fin.ext hab
    _ ≤ (range w).card := card_image_le
    _ = w := card_range w

theorem syn_sub (H : List (List ℕ)) (u v : Fin 10 → F9) (r : ℕ) :
    syn H (u - v) r = syn H u r - syn H v r := by
  simp only [syn, Pi.sub_apply, mulF_sub, sum_sub_distrib]

theorem syn_smul (H : List (List ℕ)) (a : F9) (u : Fin 10 → F9) (r : ℕ) :
    syn H (fun j => mulF a (u j)) r = mulF a (syn H u r) := by
  simp only [syn, mulF_sum]
  exact sum_congr rfl fun j _ => mulF_left_comm _ _ _

/-! ### Finite facts about `GF(9)` -/

theorem mulF_ne_zero : ∀ a y : F9, a ≠ 0 → y ≠ 0 → mulF a y ≠ 0 := by
  decide

theorem invF_ne_zero : ∀ a : F9, a ≠ 0 → invF a ≠ 0 := by
  decide

theorem mulF_invF' : ∀ a : F9, a ≠ 0 → mulF a (invF a) = (1, 0) := by
  decide

theorem encF_pos (x : F9) (hx : x ≠ 0) : 1 ≤ encF x := by
  by_contra h
  exact hx ((encF_eq_zero x).mp (by omega))

/-! ### Assembling the covering radius -/

/-- Syndromes with a zero coordinate: the identity columns. -/
theorem reach_of_zero (H : List (List ℕ)) (m : ℕ) (hm : m ≤ 10)
    (hId : ∀ r < m, ∀ r' < m, hEntry H r (10 - m + r') = if r = r' then (1, 0) else 0)
    (s : ℕ → F9) (r0 : ℕ) (hr0 : r0 < m) (hs : s r0 = 0) :
    ∃ e : Fin 10 → F9, wt e ≤ m - 1 ∧ ∀ r < m, syn H e r = s r := by
  set k := 10 - m with hk
  refine ⟨fun j => if k ≤ j.val then s (j.val - k) else 0, ?_, ?_⟩
  · unfold wt
    calc (univ.filter fun j : Fin 10 => (if k ≤ j.val then s (j.val - k) else 0) ≠ 0).card
        ≤ ((range m).erase r0).card := by
          refine card_le_card_of_injOn (fun j : Fin 10 => j.val - k) ?_ ?_
          · intro j hj
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj
            split_ifs at hj with h
            · simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio,
                Set.mem_singleton_iff]
              refine ⟨by omega, fun h' => hj (h' ▸ hs)⟩
            · exact absurd rfl hj
          · intro a ha b hb hab
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
            split_ifs at ha hb with h1 h2
            · exact Fin.ext (by simp only at hab; omega)
            all_goals simp_all
      _ = m - 1 := by rw [card_erase_of_mem (mem_range.mpr hr0), card_range]
  · intro r hr
    unfold syn
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      mulF (hEntry H r j) (if k ≤ j then s (j - k) else 0)) 10]
    have h10 : (10 : ℕ) = k + m := by omega
    rw [h10, sum_range_add]
    have z : ∑ x ∈ range k, mulF (hEntry H r x) (if k ≤ x then s (x - k) else 0) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [ite_eq_right (by simp at hx; omega), mulF_zero]
    rw [z, zero_add]
    have : ∀ x ∈ range m,
        mulF (hEntry H r (k + x)) (if k ≤ k + x then s (k + x - k) else 0) =
          if r = x then s x else 0 := by
      intro x hx
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, hk, hId r hr x (mem_range.mp hx)]
      split_ifs
      · exact mulF_one _
      · simp [mulF]
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left (mem_range.mpr hr)]

/-- The number of a normalized syndrome with all coordinates nonzero. -/
def synNum (s : ℕ → F9) (w : ℕ) : ℕ := ∑ r ∈ range w, 8 ^ r * (encF (s r) - 1)

/-- Normalized syndromes with all coordinates nonzero: the certificate. -/
theorem reach_of_cov (T B : ℕ) (H : List (List ℕ)) (m w : ℕ) (hm : m = w + 1) (hw : w ≤ 7)
    (hT : ∀ d < 128, slot T B d = slotVal H m d) (hcov : Cov T B w w 0 (8 ^ w))
    (s : ℕ → F9) (hs : ∀ r < m, s r ≠ 0) (hs1 : s w = (1, 0)) :
    ∃ e : Fin 10 → F9, wt e ≤ w ∧ ∀ r < m, syn H e r = s r := by
  have hg : ∀ r < w, encF (s r) - 1 < 8 := by
    intro r _; have := encF_lt (s r); omega
  obtain ⟨e, he⟩ := hcov (synNum s w) (Nat.zero_le _) (digits_lt 8 w _ hg)
  refine ⟨errOf w e, wt_errOf w e, fun r hr => ?_⟩
  have hd := good_spec w _ _ he r (by omega)
  rw [dig_esum T B H m w hw hT e r hr, ← syn_errOf] at hd
  rw [← decN_encF (syn H (errOf w e) r), hd, ← decN_encF (s r)]
  split_ifs with h
  · subst h; rw [hs1, encF_one]
  · rw [synNum, digit_extract 8 r w _ hg (by omega)]
    have := encF_pos (s r) (hs r hr)
    congr 1
    omega

/-- Every syndrome is reached by an error of weight `≤ w`. -/
theorem reach (T B : ℕ) (H : List (List ℕ)) (m w : ℕ) (hm : m = w + 1) (hw : w ≤ 7)
    (hT : ∀ d < 128, slot T B d = slotVal H m d)
    (hId : ∀ r < m, ∀ r' < m, hEntry H r (10 - m + r') = if r = r' then (1, 0) else 0)
    (hcov : Cov T B w w 0 (8 ^ w)) (s : ℕ → F9) :
    ∃ e : Fin 10 → F9, wt e ≤ w ∧ ∀ r < m, syn H e r = s r := by
  by_cases hz : ∃ r < m, s r = 0
  · obtain ⟨r0, hr0, h0⟩ := hz
    obtain ⟨e, he, hs⟩ := reach_of_zero H m (by omega) hId s r0 hr0 h0
    exact ⟨e, by omega, hs⟩
  · push Not at hz
    set a := s w with ha
    have ha0 : a ≠ 0 := hz w (by omega)
    obtain ⟨e, hwt, hs⟩ := reach_of_cov T B H m w hm hw hT hcov
      (fun r => mulF (invF a) (s r))
      (fun r hr => mulF_ne_zero _ _ (invF_ne_zero a ha0) (hz r hr))
      (by rw [← ha, mulF_invF a ha0])
    refine ⟨fun j => mulF a (e j), ?_, fun r hr => ?_⟩
    · refine le_trans (card_le_card fun j => ?_) hwt
      simp only [mem_filter, mem_univ, true_and]
      intro h h'
      exact h (by rw [h', mulF_zero])
    · rw [syn_smul, hs r hr, mulF_assoc, mulF_invF' a ha0, mulF_one]

/-- The symbol of an element of `GF(9)`. -/
def ofF (y : F9) : Fin 9 := ⟨encF y, encF_lt y⟩

theorem toF_ofF (y : F9) : toF (ofF y) = y := decN_encF y

/-- **Covering radius from a successful check.** -/
theorem covers (T B : ℕ) (H : List (List ℕ)) (m w : ℕ) (hm : m = w + 1) (hw : w ≤ 7)
    (hT : ∀ d < 128, slot T B d = slotVal H m d)
    (hId : ∀ r < m, ∀ r' < m, hEntry H r (10 - m + r') = if r = r' then (1, 0) else 0)
    (hcov : Cov T B w w 0 (8 ^ w)) :
    ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode H m, hammingDist x c ≤ w := by
  intro x
  obtain ⟨e, hwt, hs⟩ := reach T B H m w hm hw hT hId hcov (syn H fun j => toF (x j))
  refine ⟨fun j => ofF (toF (x j) - e j), ?_, ?_⟩
  · unfold linCode
    simp only [mem_filter, mem_univ, true_and, toF_ofF]
    intro r hr
    have := syn_sub H (fun j => toF (x j)) e r
    simp only [syn, Pi.sub_apply] at this hs
    rw [this, hs r hr, sub_self]
  · refine le_trans (le_of_eq ?_) hwt
    unfold hammingDist wt
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    constructor
    · intro h h0
      apply h
      apply toF_injective
      rw [toF_ofF, h0, sub_zero]
    · intro h h0
      apply h
      have := congrArg toF h0
      rw [toF_ofF] at this
      exact (sub_eq_self.mp this.symm)

end MdsQ9
