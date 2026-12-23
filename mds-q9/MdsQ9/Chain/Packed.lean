/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.LayersC
public import MdsQ9.Chain.Cand16

/-!
# The packed cover checker (stage 5b, part 1)

The checker `ecTo` of `MdsQ9/Chain/Closed.lean` is run unchanged, but on a packed vertex set:
word `i` of the candidate list `L` is the vertex `4 i + 3`, the top bit of a 4-bit field. The
4-bit fields carry agreement counters, as in the candidate checker `Cand16.lean`:

* the tables `rows` are `tab16 L j v` (bit `4 i` set iff digit `j` of word `i` is `v`);
* the vertices hitting a pattern `P` are `patMaskP rows TOP P`: the top bits `TOP = top16 L`,
  cut down by `8 * tab16 L j v` for every `(j, v) ∈ P` (field bit 3 set iff digit `j` is `v`);
* the conflict mask of vertex `4 u + 3` is `confP`: the counters
  `root16 (8 - k) L + ∑ j < n, tab16 L j (digit j of word u)` hold `8 - k + agreements` in each
  field, so bit 3 of field `v` is set iff words `u` and `v` agree in at least `k` coordinates
  (`n ≤ k + 7`, so no field overflows). These are `n` additions instead of one mask per
  `k`-subset of the coordinates (`confMask`).

`union_solsP` is the union step `union_solsC` of `LayersC.lean` with this vertex set; the
solutions are read off with `filterBitsP` (bit `4 i + 3` selects word `i`).
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### Fields of 4 bits -/

theorem testBit_add_mul16 (c z x : ℕ) (hc : c < 16) :
    (c + 16 * z).testBit x = if x < 4 then c.testBit x else z.testBit (x - 4) := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, add_comm, Nat.testBit_two_pow_mul_add _ (by omega)]

theorem testBit_field (c z i : ℕ) (hc : c < 16) :
    (c + 16 * z).testBit (4 * (i + 1) + 3) = z.testBit (4 * i + 3) := by
  rw [testBit_add_mul16 _ _ _ hc, ite_eq_right (by omega), show 4 * (i + 1) + 3 - 4 = 4 * i + 3 by omega]

theorem testBit_field0 (c z : ℕ) (hc : c < 16) : (c + 16 * z).testBit 3 = decide (8 ≤ c) := by
  rw [testBit_add_mul16 _ _ _ hc, ite_eq_left (by omega)]
  revert c
  decide

theorem testBit_field0' (c z : ℕ) (hc : c < 16) : (c + 16 * z).testBit 0 = decide (c % 2 = 1) := by
  rw [testBit_add_mul16 _ _ _ hc, ite_eq_left (by omega)]
  revert c
  decide

theorem top16_testBit (R : List ℕ) (i : ℕ) : (top16 R).testBit (4 * i + 3) = decide (i < R.length) := by
  induction R generalizing i with
  | nil => simp [top16]
  | cons a R ih =>
    cases i with
    | zero => rw [top16, testBit_field0 _ _ (by norm_num)]; simp
    | succ i => rw [top16, testBit_field _ _ _ (by norm_num), ih]; simp

theorem tab16_testBit (R : List ℕ) (j v i : ℕ) :
    (tab16 R j v).testBit (4 * i) = decide (i < R.length ∧ dgt9 (R.getD i 0) j = v) := by
  induction R generalizing i with
  | nil => simp [tab16]
  | cons a R ih =>
    cases i with
    | zero =>
      rw [tab16, show 4 * 0 = 0 by rfl, testBit_field0' _ _ (by split_ifs <;> norm_num)]
      split_ifs with h <;> simp [h]
    | succ i =>
      rw [tab16, testBit_add_mul16 _ _ _ (by split_ifs <;> norm_num), ite_eq_right (by omega),
        show 4 * (i + 1) - 4 = 4 * i by omega, ih]
      simp

/-- The counters `pack16` in field `i`: bit 3 is set iff the field reaches `8`. -/
theorem pack16_testBit (b : ℕ) (R : List ℕ) (u : ℕ → ℕ) (j : ℕ)
    (h : ∀ a ∈ R, b + cntA a u j < 16) (i : ℕ) :
    (pack16 b R u j &&& top16 R).testBit (4 * i + 3) =
      decide (i < R.length ∧ 8 ≤ b + cntA (R.getD i 0) u j) := by
  rw [Nat.testBit_land, top16_testBit]
  induction R generalizing i with
  | nil => simp
  | cons a R ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    cases i with
    | zero => rw [pack16, testBit_field0 _ _ ha]; simp
    | succ i =>
      rw [pack16, testBit_field _ _ _ ha]
      have := ih' i
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ]
      exact this

theorem cntA_le (a : ℕ) (u : ℕ → ℕ) (j : ℕ) : cntA a u j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cntA]; split_ifs <;> omega

theorem cntA_dgt9 (n a b : ℕ) : cntA a (dgt9 b) n = agr n a b := by
  rw [cntA_eq_sum, agr_eq]

theorem agr_swap (n a b : ℕ) : agr n a b = agr n b a := by
  rw [agr_eq, agr_eq]
  exact sum_congr rfl fun i _ => by simp only [eq_comm]

/-! ### The checker -/

/-- The sum of the table entries of the first `j` digits of `w`. -/
def psum (rows : List (List ℕ)) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => psum rows w j + colMask rows j (dgt9 w j)

/-- The packed conflict mask of vertex `x = 4 u + 3` (word `slotW PW 32 u`). -/
def confP (rows : List (List ℕ)) (OFF TOP PW n x : ℕ) : ℕ :=
  (OFF + psum rows (slotW PW 32 (x / 4)) n) &&& TOP

/-- The packed vertices hitting the pattern `P`. -/
def patMaskP (rows : List (List ℕ)) (TOP : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => TOP
  | p :: P => 8 * colMask rows p.1 p.2 &&& patMaskP rows TOP P

/-- The words of `L` whose vertex `4 i + 3` is in `m`. -/
def filterBitsP : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, a :: L => if m / 8 % 2 = 1 then a :: filterBitsP (m / 16) L else filterBitsP (m / 16) L

theorem mem_filterBitsP : ∀ (L : List ℕ) (m x : ℕ),
    x ∈ filterBitsP m L ↔ ∃ i < L.length, m.testBit (4 * i + 3) = true ∧ L.getD i 0 = x := by
  intro L
  induction L with
  | nil => intro m x; simp [filterBitsP]
  | cons a L ih =>
    intro m x
    have h3 : m.testBit 3 = true ↔ m / 8 % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp
    have hs : ∀ i, m.testBit (4 * (i + 1) + 3) = (m / 16).testBit (4 * i + 3) := by
      intro i
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_div_two_pow,
        show 4 * (i + 1) + 3 = 4 * i + 3 + 4 by omega]
    constructor
    · intro hx
      simp only [filterBitsP] at hx
      split_ifs at hx with hm
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨0, by simp, h3.mpr hm, rfl⟩
        · obtain ⟨i, hi, hb, he⟩ := (ih _ x).mp hx
          exact ⟨i + 1, by simp; omega, by rw [hs]; exact hb, by simpa using he⟩
      · obtain ⟨i, hi, hb, he⟩ := (ih _ x).mp hx
        exact ⟨i + 1, by simp; omega, by rw [hs]; exact hb, by simpa using he⟩
    · rintro ⟨i, hi, hb, he⟩
      simp only [filterBitsP]
      cases i with
      | zero =>
        have hm := h3.mp hb
        rw [ite_eq_left hm]
        simp only [List.getD_cons_zero] at he
        exact List.mem_cons.mpr (Or.inl he.symm)
      | succ i =>
        have hx : x ∈ filterBitsP (m / 16) L :=
          (ih _ x).mpr ⟨i, by simp at hi; omega, by rw [← hs]; exact hb, by simpa using he⟩
        split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact hx

section Tables

variable {n : ℕ} {L : List ℕ} {rows : List (List ℕ)}

theorem psum_eq (hrows : ∀ j < n, ∀ v < 9, colMask rows j v = tab16 L j v) (b w : ℕ) :
    ∀ j ≤ n, root16 b L + psum rows w j = pack16 b L (dgt9 w) j := by
  intro j hj
  induction j with
  | zero => rw [pack16_zero]; rfl
  | succ j ih =>
    rw [psum, ← add_assoc, ih (by omega), pack16_succ,
      hrows j (by omega) (dgt9 w j) (Nat.mod_lt _ (by norm_num))]

theorem patMaskP_testBit (hrows : ∀ j < n, ∀ v < 9, colMask rows j v = tab16 L j v)
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < n ∧ p.2 < 9) (i : ℕ) :
    (patMaskP rows (top16 L) P).testBit (4 * i + 3) = true ↔
      i < L.length ∧ ∀ p ∈ P, dgt9 (L.getD i 0) p.1 = p.2 := by
  induction P with
  | nil => simp [patMaskP, top16_testBit]
  | cons p P ih =>
    have hp := hP p List.mem_cons_self
    rw [patMaskP, Nat.testBit_land, Bool.and_eq_true, ih fun q hq => hP q (List.mem_cons_of_mem p hq),
      hrows p.1 hp.1 p.2 hp.2, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_two_pow_mul,
      show 4 * i + 3 - 3 = 4 * i by omega, tab16_testBit]
    simp only [show 4 * i + 3 ≥ 3 by omega, decide_true, Bool.true_and, decide_eq_true_eq,
      List.mem_cons, forall_eq_or_imp]
    tauto

/-- The packed conflict masks never mark two vertices with fewer than `k` agreements. -/
theorem confP_false {k PW : ℕ} (hk : k ≤ 8) (hnk : n ≤ k + 7)
    (hrows : ∀ j < n, ∀ v < 9, colMask rows j v = tab16 L j v) (hPW : packChk 32 PW L = true)
    {u v : ℕ} (hu : u < L.length) (hagr : agr n (L.getD u 0) (L.getD v 0) < k) :
    (confP rows (root16 (8 - k) L) (top16 L) PW n (4 * u + 3)).testBit (4 * v + 3) = false := by
  rw [confP, show (4 * u + 3) / 4 = u by omega, packChk_spec 32 L PW hPW u hu,
    psum_eq hrows _ _ n le_rfl,
    pack16_testBit _ _ _ _ (fun a _ => by have := cntA_le a (dgt9 (L.getD u 0)) n; omega),
    cntA_dgt9, agr_swap]
  simp only [decide_eq_false_iff_not, not_and, not_le]
  intro _
  omega

end Tables

/-! ### The union step on the packed vertex set -/

/-- **The union step, packed.** As `union_solsC`, with word `i` of `L` as vertex `4 i + 3`, the
hit masks `patMaskP` and the conflict masks `confP` over the tables `rows = tab16 L`. -/
theorem union_solsP {n t : ℕ} (htn : t < n) (hn8 : n ≤ t + 8) (ht8 : t + 1 ≤ 8)
    {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L)
    (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {rows : List (List ℕ)} (hrows : ∀ j < n, ∀ v < 9, colMask rows j v = tab16 L j v)
    {PW : ℕ} (hPW : packChk 32 PW L = true) {OFF TOP : ℕ} (hOFF : OFF = root16 (8 - (t + 1)) L)
    (hTOP : TOP = top16 L)
    {okP : List (ℕ × ℕ) → Bool}
    (hok : ∀ P, okP P = true → patOk n (t + 1) P = true ∧ noHit R P = true) {root : ECRec}
    (hroot : ecNode (patMaskP rows TOP) okP 0 TOP root = true)
    {sols : List ℕ}
    (hsub : ∀ i < root.2.length, ECClosed (patMaskP rows TOP) (confP rows OFF TOP PW n) okP sols
      (ecChild (confP rows OFF TOP PW n) 0 TOP (root.2.getD i 0))) :
    ∃ m ∈ sols, prefN Y = ofList n (filterBitsP m L) := by
  subst hOFF hTOP
  set N := L.length with hNdef
  have hsubL := prefN_sub hY hsh hcand
  let U : Finset ℕ := (range N).filter fun i => dec n (L.getD i 0) ∈ prefN Y
  have hU : ∀ i, i ∈ U ↔ i < N ∧ dec n (L.getD i 0) ∈ prefN Y := fun i => by simp [U]
  let U4 : Finset ℕ := U.image fun i => 4 * i + 3
  have hU4 : ∀ x, x ∈ U4 ↔ ∃ i, i ∈ U ∧ x = 4 * i + 3 := fun x => by
    simp only [U4, mem_image]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩
  have hU4i : ∀ i, 4 * i + 3 ∈ U4 ↔ i ∈ U := fun i => by
    rw [hU4]
    exact ⟨fun ⟨j, hj, he⟩ => by rwa [show i = j by omega], fun h => ⟨i, h, rfl⟩⟩
  have hnc : ∀ x ∈ U4, ∀ y ∈ U4, x ≠ y →
      (confP rows (root16 (8 - (t + 1)) L) (top16 L) PW n x).testBit y = false := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := (hU4 x).mp hx
    obtain ⟨v, hv, rfl⟩ := (hU4 y).mp hy
    have huv : u ≠ v := fun h => hxy (by rw [h])
    rw [hU] at hu hv
    refine confP_false (by omega) (by omega) hrows hPW hu.1 ?_
    obtain ⟨wu, hwu, hlu, hiu⟩ := mem_prefN.mp hu.2
    obtain ⟨wv, hwv, hlv, hiv⟩ := mem_prefN.mp hv.2
    have hne : wu ≠ wv := by
      intro h
      rw [h, hiv] at hiu
      exact huv (dec_injOn hnd hlt hu.1 hv.1 hiu.symm)
    have h1 := hY.2 _ hwu _ hwv hne
    rw [hammingDist_last, hiu, hiv] at h1
    have := hammingDist_dec_add_agr n (L.getD u 0) (L.getD v 0)
    split_ifs at h1 <;> omega
  have hhit : ∀ P, okP P = true → ∃ x ∈ U4, (patMaskP rows (top16 L) P).testBit x = true := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := hok P hP
    have hY' : IsCode Y (9 ^ (t + 1)) (n + 1 - (t + 1) + 1) := by
      rwa [show n + 1 - (t + 1) = n - t by omega]
    obtain ⟨w, hw, hwP⟩ := exists_hit hY' (by omega) (patOk_mono (Nat.le_succ n) hP1)
    have hval := patOk_valid hP1
    have hdig : ∀ {a : ℕ}, dec n a = initW w → ∀ p ∈ P, dgt9 a p.1 = p.2 := by
      intro a ha p hp
      rw [dgt9_of_dec ha (hval p hp).1]
      obtain ⟨_, h⟩ := hwP p hp
      exact h
    by_cases hl : w (Fin.last n) = 0
    · exfalso
      have : initW w ∈ shorten Y := by rw [mem_shorten, ← hl, snocW_initW]; exact hw
      rw [hsh] at this
      obtain ⟨a, ha, hae⟩ := mem_ofList.mp this
      have := List.all_eq_true.mp hP2 a ha
      simp only [Bool.not_eq_true', List.all_eq_false, beq_iff_eq] at this
      obtain ⟨p, hp, hne⟩ := this
      exact hne (hdig hae p hp)
    · have hx : initW w ∈ prefN Y := mem_prefN.mpr ⟨w, hw, hl, rfl⟩
      obtain ⟨a, ha, hae⟩ := mem_ofList.mp (hsubL hx)
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
      rw [← List.getD_eq_getElem _ 0 hu] at hae
      refine ⟨4 * u + 3, (hU4i u).mpr ((hU u).mpr ⟨hu, by rw [hae]; exact hx⟩), ?_⟩
      rw [patMaskP_testBit hrows hval]
      exact ⟨hu, hdig hae⟩
  have hI : ECInv U4 (0, top16 L) := by
    refine ⟨fun i h => by simp at h, fun x hx _ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (hU4 x).mp hx
    rw [top16_testBit]
    exact decide_eq_true ((hU i).mp hi).1
  obtain ⟨m, hm, hmU⟩ := ec_splitC hnc hhit hI hroot hsub
  refine ⟨m, hm, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp (hsubL hx)
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    have huU : u ∈ U := (hU u).mpr ⟨hu, by rw [List.getD_eq_getElem _ _ hu]; exact hx⟩
    refine mem_ofList.mpr ⟨_, (mem_filterBitsP L m _).mpr
      ⟨u, hu, (hmU _).mp ((hU4i u).mpr huU), ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hu]
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hx
    obtain ⟨u, hu, hmu, rfl⟩ := (mem_filterBitsP L m a).mp ha
    exact ((hU u).mp ((hU4i u).mp ((hmU _).mpr hmu))).2

end MdsQ9.Chain
