/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.IsoN

/-!
# The layer step with search trees (stage 3 part 2)

For a code `Y` of length `n + 1` with `9^(t+1)` words and minimum distance `n − t + 1`, whose
shortening is a listed code `R` and whose prefixes (words with last symbol `≠ 0`) are the listed
vertices `L`:

* every layer `c ≠ 0` is a set of vertices that hits every pattern of `t` columns (OA property
  of the layer code) and has no two vertices agreeing in `t` coordinates;
* the search-tree checker (`ecRun_spec`, split at the root: `ec_split`) lists all such sets,
  `exists_rho` turns the listed partition into the color map, and the iso checker maps a word
  list `Dl` into `Y` (`layers_iso`).

`ec_split` also serves the union step of K5.1 (`n08k2-02`): there the vertices are the
candidates, the patterns have `t + 1` columns and must miss the shortening.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- The search split at the root: the root record is checked by `ecNode`, each child by its own
run of `ecRun`. -/
theorem ec_split {H : List (ℕ × ℕ) → ℕ} {conf : ℕ → ℕ} {okP : List (ℕ × ℕ) → Bool}
    {sols : List ℕ} {U : Finset ℕ}
    (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false)
    (hhit : ∀ P, okP P = true → ∃ u ∈ U, (H P).testBit u = true) {S A : ℕ} (hI : ECInv U (S, A))
    {r : ECRec} (hr : ecNode H okP S A r = true)
    (hsub : ∀ i < r.2.length, ∃ (f : ℕ) (cs : List ECRec),
      ecRun H conf okP sols f cs [ecChild conf S A (r.2.getD i 0)] = true) :
    ∃ m ∈ sols, ∀ i, i ∈ U ↔ m.testBit i = true := by
  obtain ⟨u, hu, hIu⟩ := ecNode_spec hnc hhit hI hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨f, cs, h⟩ := hsub i hi
  rw [List.getD_eq_getElem _ _ hi] at h
  exact ecRun_spec hnc hhit _ _ _ h ⟨_, List.mem_singleton_self _, hIu⟩

/-! ### Sub-lists by a bit set -/

/-- The entries `L[i]` with bit `i` of `m` set. -/
def filterBits : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, a :: L => if m % 2 = 1 then a :: filterBits (m / 2) L else filterBits (m / 2) L

theorem mem_filterBits : ∀ (L : List ℕ) (m x : ℕ),
    x ∈ filterBits m L ↔ ∃ i < L.length, m.testBit i = true ∧ L.getD i 0 = x := by
  intro L
  induction L with
  | nil => intro m x; simp [filterBits]
  | cons a L ih =>
    intro m x
    have key : (∃ i < (a :: L).length, m.testBit i = true ∧ (a :: L).getD i 0 = x) ↔
        (m % 2 = 1 ∧ a = x) ∨ ∃ i < L.length, (m / 2).testBit i = true ∧ L.getD i 0 = x := by
      constructor
      · rintro ⟨i, hi, hb, hx⟩
        cases i with
        | zero =>
          left
          simp only [Nat.testBit_zero, decide_eq_true_eq] at hb
          exact ⟨hb, by simpa using hx⟩
        | succ i =>
          right
          rw [Nat.testBit_succ] at hb
          exact ⟨i, by simpa using hi, hb, by simpa using hx⟩
      · rintro (⟨hb, rfl⟩ | ⟨i, hi, hb, hx⟩)
        · exact ⟨0, by simp, by simpa [Nat.testBit_zero] using hb, rfl⟩
        · exact ⟨i + 1, by simpa using hi, by rw [Nat.testBit_succ]; exact hb, by simpa using hx⟩
    rw [key, ← ih]
    simp only [filterBits]
    split_ifs with h
    · simp only [List.mem_cons, h, true_and]
      constructor
      · rintro (rfl | hx); · left; rfl
        · right; exact hx
      · rintro (rfl | hx); · left; rfl
        · right; exact hx
    · simp [h]

/-- Bit `v` of the mask of digit `dgt9 x j` is set, for every word `x` (number `v`) of the list. -/
def bitChk (n : ℕ) (M : List (List ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | v, x :: L => (List.range n).all (fun j => (colMask M j (dgt9 x j)).testBit v) && bitChk n M (v + 1) L

theorem bitChk_spec (n : ℕ) (M : List (List ℕ)) :
    ∀ (L : List ℕ) (v0 : ℕ), bitChk n M v0 L = true →
      ∀ v < L.length, ∀ j < n, (colMask M j (dgt9 (L.getD v 0) j)).testBit (v0 + v) = true := by
  intro L
  induction L with
  | nil => intro _ _ v hv; simp at hv
  | cons x L ih =>
    intro v0 h v hv j hj
    simp only [bitChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    cases v with
    | zero => simpa using h.1 j hj
    | succ v =>
      have := ih (v0 + 1) h.2 v (by simpa using hv) j hj
      simpa [show v0 + (v + 1) = v0 + 1 + v by omega] using this

/-- The column masks `M` of the word list `L` (`N` words), checked bit by bit: `n` rows of 9
masks below `2^N`, the masks of a row pairwise disjoint, and bit `v` set in the mask of the digit
of word `v`. Cheaper in the kernel than building `mkMasks n L`. -/
def maskChk (n N : ℕ) (M : List (List ℕ)) (L : List ℕ) : Bool :=
  L.length == N && M.length == n && M.all (fun row => row.length == 9) &&
    (List.range n).all (fun j => (List.range 9).all fun a => decide (colMask M j a < 2 ^ N) &&
      (List.range 9).all fun b => a == b || colMask M j a &&& colMask M j b == 0) &&
    bitChk n M 0 L

theorem maskChk_spec {n N : ℕ} {M : List (List ℕ)} {L : List ℕ} (h : maskChk n N M L = true) :
    M = mkMasks n L := by
  simp only [maskChk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hN, hn⟩, hrow⟩, hmask⟩, hbit⟩ := h
  have hbit' := bitChk_spec n M L 0 hbit
  have hcol : ∀ j < n, ∀ a < 9, colMask M j a = mkMask j a L := by
    intro j hj a ha
    apply Nat.eq_of_testBit_eq
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [mkMask_testBit]
    constructor
    · intro hv
      have hvN : v < L.length := by
        by_contra hge
        have := Nat.testBit_lt_two_pow ((hmask j hj a ha).1.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega : N ≤ v)))
        rw [this] at hv; exact absurd hv (by simp)
      refine ⟨hvN, ?_⟩
      by_contra hne
      have hb := hbit' v hvN j hj
      rw [zero_add] at hb
      have hd : dgt9 (L.getD v 0) j < 9 := Nat.mod_lt _ (by norm_num)
      have h0 := (hmask j hj a ha).2 _ hd
      rcases h0 with h0 | h0
      · exact hne (by simpa using h0.symm)
      · have := congrArg (fun x => x.testBit v) h0
        simp only [Nat.testBit_and, hv, hb, Bool.and_self, Nat.zero_testBit] at this
        exact absurd this (by simp)
    · rintro ⟨hvN, rfl⟩
      simpa using hbit' v hvN j hj
  apply List.ext_getElem
  · simp [mkMasks, hn]
  intro j h1 h2
  have hj : j < n := by rw [← hn]; exact h1
  have hrj : M[j].length = 9 := hrow _ (List.getElem_mem _)
  simp only [mkMasks, List.getElem_map, List.getElem_range]
  apply List.ext_getElem
  · simp [hrj]
  intro a h3 h4
  have ha : a < 9 := by rw [← hrj]; exact h3
  simp only [List.getElem_map, List.getElem_range]
  have := hcol j hj a ha
  simp only [colMask, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h3] at this
  exact this

/-- `partCol` from vertex `a` on, as a tail call (no deep recursion in the kernel). -/
def partColT (sols : List ℕ) (PG : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => Nat.ble 1 (slotW PG 4 a) && Nat.ble (slotW PG 4 a) 8 &&
      (sols.getD (slotW PG 4 a - 1) 0).testBit a && partColT sols PG (a + 1) k

theorem partCol_of_T_aux (sols : List ℕ) (PG : ℕ) :
    ∀ k a, partCol sols PG a = true → partColT sols PG a k = true → partCol sols PG (a + k) = true := by
  intro k
  induction k with
  | zero => intro a h _; exact h
  | succ k ih =>
    intro a h hT
    simp only [partColT, Bool.and_eq_true] at hT
    have h1 : partCol sols PG (a + 1) = true := by
      simp only [partCol, Bool.and_eq_true]
      exact ⟨⟨⟨h, hT.1.1.1⟩, hT.1.1.2⟩, hT.1.2⟩
    rw [show a + (k + 1) = a + 1 + k by omega]
    exact ih (a + 1) h1 hT.2

theorem partCol_of_T {sols : List ℕ} {PG N : ℕ} (h : partColT sols PG 0 N = true) :
    partCol sols PG N = true := by
  simpa using partCol_of_T_aux sols PG N 0 rfl h

theorem filterBits_sublist : ∀ (L : List ℕ) (m : ℕ), (filterBits m L).Sublist L := by
  intro L
  induction L with
  | nil => intro m; simp [filterBits]
  | cons a L ih =>
    intro m
    simp only [filterBits]
    split_ifs
    · exact (ih _).cons_cons a
    · exact (ih _).cons a

/-! ### Prefixes and candidates -/

theorem prefN_sub {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L) :
    prefN Y ⊆ ofList n L := fun c hc => enc_mem_ofList (hcand c (prefN_far hY hsh hc))

/-- Too few candidates: no code. -/
theorem no_speciesN {n t : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) (ht : t < n) {R L : List ℕ}
    (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L)
    (hlen : L.length < 9 ^ (t + 1) - 9 ^ t) : False := by
  have := card_le_card (prefN_sub hY hsh hcand)
  rw [card_prefN hY ht] at this
  have := card_ofList_le n L
  omega

/-- The vertex `v` of the prefix list and its word in `Y`. -/
theorem exists_word {n : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)} {L : List ℕ}
    (hL : prefN Y = ofList n L) :
    ∀ v < L.length, ∃ w ∈ Y, w (Fin.last n) ≠ 0 ∧ initW w = dec n (L.getD v 0) := by
  intro v hv
  have : dec n (L.getD v 0) ∈ prefN Y := by
    rw [hL, List.getD_eq_getElem _ _ hv]
    exact mem_ofList.mpr ⟨_, List.getElem_mem _, rfl⟩
  exact mem_prefN.mp this

/-- A word of the prefixes is a vertex. -/
theorem exists_index {n : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)} {L : List ℕ}
    (hL : prefN Y = ofList n L) {x : Fin n → Fin 9} (hx : x ∈ prefN Y) :
    ∃ v < L.length, dec n (L.getD v 0) = x := by
  rw [hL] at hx
  obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hx
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ha
  exact ⟨v, hv, by rw [List.getD_eq_getElem _ _ hv]⟩

/-- Digits of a vertex word against a word of `Y` with that prefix. -/
theorem dgt9_of_dec {n : ℕ} {a : ℕ} {x : Fin n → Fin 9} (h : dec n a = x) {j : ℕ} (hj : j < n) :
    dgt9 a j = (x ⟨j, hj⟩ : ℕ) := by
  rw [← h]; rfl

theorem patOk_mono {n n' k : ℕ} (h : n ≤ n') {P : List (ℕ × ℕ)} (hP : patOk n k P = true) :
    patOk n' k P = true := by
  simp only [patOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP ⊢
  exact ⟨hP.1, fun p hp => ⟨by have := (hP.2 p hp).1; omega, (hP.2 p hp).2⟩⟩

theorem patOk_valid {n k : ℕ} {P : List (ℕ × ℕ)} (hP : patOk n k P = true) :
    ∀ p ∈ P, p.1 < n ∧ p.2 < 9 := by
  simp only [patOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hP
  exact hP.2

/-! ### The layer step -/

/-- **The layer step.** `Y` (length `n + 1`, `9^(t+1)` words, distance `n − t + 1`) has the
shortening `R` (packed in `PR`) and the prefixes `L` (packed in `PW`); the layer search over the
patterns of `t` columns is checked (`Ts`, `root`, `fs`, `css`, `layers`), and so are the colors
`PG` and the iso `sig, pi` from the word list `Dl` onto `Y_g` (indices `Xl`). Then the image of
`Dl`, followed by a symbol permutation `τ` of the last coordinate, lies in `Y`. -/
theorem layers_iso {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hL : prefN Y = ofList n L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {PW PR PG : ℕ} (hPW : packChk 32 PW L = true) (hPR : packChk 32 PR R = true)
    (hRlt : ∀ a ∈ R, a < 9 ^ n)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {Ts : List (List ℕ)} (hTs : tsOk n t Ts = true)
    {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (patOk n t) 0 (2 ^ L.length - 1) root = true)
    {layers : List ℕ}
    (hsub : ∀ i < root.2.length, ∃ (f : ℕ) (cs : List ECRec),
      ecRun (patMask M (2 ^ L.length - 1))
        (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) (patOk n t) layers f cs
        [ecChild (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) 0 (2 ^ L.length - 1)
          (root.2.getD i 0)] = true)
    (hpb : partBase layers L.length = true) (hpc : partCol layers PG L.length = true)
    {sig : List ℕ} {pi : List (List ℕ)} (hsig : isPermL n sig = true)
    (hpi : ∀ j : Fin (n + 1), isPermL 8 (pi.getD j []) = true) {Dl Xl : List ℕ}
    (hiso : isoL (n + 1) sig pi (ywN n R.length PR PW PG) Dl Xl = true)
    (hXl : Xl.all (fun x => decide (x < R.length + L.length)) = true) :
    ∃ τ : Equiv.Perm (Fin 9), ∀ d ∈ Dl,
      equivMap (permOf n sig hsig) (piLastN (fun j => permOf 8 (pi.getD j []) (hpi j)) τ)
        (dec (n + 1) d) ∈ Y := by
  set N := L.length with hNdef
  have hPWv : ∀ v < N, slotW PW 32 v = L.getD v 0 := packChk_spec 32 L PW hPW
  have hPRv : ∀ x < R.length, slotW PR 32 x = R.getD x 0 := packChk_spec 32 R PR hPR
  have hLlt : ∀ v < N, L.getD v 0 < 9 ^ n := fun v hv => by
    rw [List.getD_eq_getElem _ _ hv]; exact hlt _ (List.getElem_mem _)
  -- the words of the vertices
  choose! W hWY hWl hWi using exists_word hL
  let f : ℕ → Fin 9 := fun v => W v (Fin.last n)
  have hd2 : 2 ≤ n - t + 1 := by omega
  have hWuniq : ∀ v < N, ∀ w ∈ Y, initW w = dec n (L.getD v 0) → w = W v := fun v hv w hw h =>
    eq_of_initW hY hd2 hw (hWY v hv) (by rw [h, hWi v hv])
  have hW : ∀ v < N, snocW (dec n (L.getD v 0)) (f v) = W v := by
    intro v hv; rw [← hWi v hv, snocW_initW]
  -- each color class is a listed layer
  have hcls : ∀ v < N, ∃ m ∈ layers, ∀ w, (w < N ∧ f w = f v) ↔ m.testBit w = true := by
    intro v0 hv0
    set c := f v0
    have hc0 : c ≠ 0 := hWl v0 hv0
    let U : Finset ℕ := (range N).filter fun w => f w = c
    have hU : ∀ w, w ∈ U ↔ w < N ∧ f w = c := fun w => by simp [U]
    have hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        (confMask M (2 ^ N - 1) (slotW PW 32 u) Ts).testBit v = false := by
      intro u hu v hv huv
      rw [hU] at hu hv
      rw [hPWv u hu.1, hM]
      refine confMask_false hTs ?_
      have hne : W u ≠ W v := by
        intro h
        have := congrArg initW h
        rw [hWi u hu.1, hWi v hv.1] at this
        exact huv (dec_injOn hnd hlt hu.1 hv.1 this)
      have h1 := hY.2 _ (hWY u hu.1) _ (hWY v hv.1) hne
      rw [hammingDist_last, hWi u hu.1, hWi v hv.1] at h1
      have hfe : W u (Fin.last n) = W v (Fin.last n) := hu.2.trans hv.2.symm
      rw [hfe] at h1
      simp only [ne_eq, not_true_eq_false, ite_false, zero_add] at h1
      have := hammingDist_dec_add_agr n (L.getD u 0) (L.getD v 0)
      omega
    have hhit : ∀ P, patOk n t P = true → ∃ u ∈ U, (patMask M (2 ^ N - 1) P).testBit u = true := by
      intro P hP
      obtain ⟨x, hx, hxP⟩ := exists_hit (isCode_layer hY htn.le c) htn.le hP
      have hxY := mem_layer.mp hx
      have hxp : x ∈ prefN Y := mem_prefN.mpr ⟨_, hxY, by rwa [snocW_last], initW_snocW x c⟩
      obtain ⟨u, hu, hux⟩ := exists_index hL hxp
      have hWu : snocW x c = W u := hWuniq u hu _ hxY (by rw [initW_snocW, hux])
      refine ⟨u, (hU u).mpr ⟨hu, ?_⟩, ?_⟩
      · show W u (Fin.last n) = c
        rw [← hWu, snocW_last]
      · rw [hM, patMask_mkMasks_testBit rfl (patOk_valid hP)]
        refine ⟨hu, fun p hp => ?_⟩
        obtain ⟨hpn, hpv⟩ := hxP p hp
        rw [dgt9_of_dec hux hpn, hpv]
    have hroot' : ecNode (patMask M (2 ^ N - 1)) (patOk n t) 0 (2 ^ N - 1) root = true := hroot
    obtain ⟨m, hm, hmU⟩ := ec_split hnc hhit (ecInv_root fun i hi => by rw [hU] at hi; exact hi.1)
      hroot' hsub
    exact ⟨m, hm, fun w => by rw [← hU, hmU]⟩
  obtain ⟨ρ, hfρ, hinj, hρ0⟩ := exists_rho hpb hpc f (fun v hv => hWl v hv) hcls
  obtain ⟨τ, hτ0, hτ⟩ := exists_tau ρ hinj hρ0
  refine ⟨τ, fun d hd => ?_⟩
  obtain ⟨hlen, hsp⟩ := isoL_spec (n + 1) sig pi _ Dl Xl hiso
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hpsi := hsp i hi
  rw [List.getD_eq_getElem _ _ hi] at hpsi
  rw [equivMap_piLastN, ← dec_psiRN n sig pi hsig hpi, hpsi]
  have hx : Xl.getD i 0 < R.length + N := by
    have := List.all_eq_true.mp hXl (Xl.getD i 0)
      (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    simpa using this
  refine mem_of_ywN τ hτ0 (fun x hx => ?_) (fun v hv => ?_) hx
  · rw [hPRv x hx, List.getD_eq_getElem _ _ hx]
    refine ⟨hRlt _ (List.getElem_mem _), ?_⟩
    rw [← mem_shorten, hsh]
    exact mem_ofList.mpr ⟨_, List.getElem_mem _, rfl⟩
  · have hcol := (partCol_spec _ hpc) v hv
    refine ⟨by rw [hPWv v hv]; exact hLlt v hv, by omega, ?_⟩
    rw [hPWv v hv, hτ _ hcol.1 hcol.2.1, ← hfρ v hv, hW v hv]
    exact hWY v hv

/-! ### The union step -/

/-- No word of `R` hits the pattern `P`. -/
def noHit (R : List ℕ) (P : List (ℕ × ℕ)) : Bool :=
  R.all fun a => !(P.all fun p => dgt9 a p.1 == p.2)

/-- **The union step.** The prefixes of `Y` (length `n + 1`, `9^(t+1)` words) are candidates
`L` of the shortening `R`; they hit every pattern of `t + 1` columns that `R` misses, and no two
agree in `t + 1` coordinates. The search over these patterns lists all such sets (`sols`), so
the prefixes are the candidates of one listed set. With `sols = []` there is no such code. -/
theorem union_sols {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L)
    (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n) {PW : ℕ} (hPW : packChk 32 PW L = true)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {Ts : List (List ℕ)}
    (hTs : tsOk n (t + 1) Ts = true) {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (fun P => patOk n (t + 1) P && noHit R P) 0
      (2 ^ L.length - 1) root = true)
    {sols : List ℕ}
    (hsub : ∀ i < root.2.length, ∃ (f : ℕ) (cs : List ECRec),
      ecRun (patMask M (2 ^ L.length - 1))
        (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts)
        (fun P => patOk n (t + 1) P && noHit R P) sols f cs
        [ecChild (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) 0 (2 ^ L.length - 1)
          (root.2.getD i 0)] = true) :
    ∃ m ∈ sols, prefN Y = ofList n (filterBits m L) := by
  set N := L.length with hNdef
  have hPWv : ∀ v < N, slotW PW 32 v = L.getD v 0 := packChk_spec 32 L PW hPW
  have hsubL := prefN_sub hY hsh hcand
  let U : Finset ℕ := (range N).filter fun i => dec n (L.getD i 0) ∈ prefN Y
  have hU : ∀ i, i ∈ U ↔ i < N ∧ dec n (L.getD i 0) ∈ prefN Y := fun i => by simp [U]
  have hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      (confMask M (2 ^ N - 1) (slotW PW 32 u) Ts).testBit v = false := by
    intro u hu v hv huv
    rw [hU] at hu hv
    rw [hPWv u hu.1, hM]
    refine confMask_false hTs ?_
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
  have hhit : ∀ P, (patOk n (t + 1) P && noHit R P) = true →
      ∃ u ∈ U, (patMask M (2 ^ N - 1) P).testBit u = true := by
    intro P hP
    rw [Bool.and_eq_true] at hP
    have hY' : IsCode Y (9 ^ (t + 1)) (n + 1 - (t + 1) + 1) := by
      rwa [show n + 1 - (t + 1) = n - t by omega]
    obtain ⟨w, hw, hwP⟩ := exists_hit hY' (by omega) (patOk_mono (Nat.le_succ n) hP.1)
    have hval := patOk_valid hP.1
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
      have := List.all_eq_true.mp hP.2 a ha
      simp only [Bool.not_eq_true', List.all_eq_false, beq_iff_eq] at this
      obtain ⟨p, hp, hne⟩ := this
      exact hne (hdig hae p hp)
    · have hx : initW w ∈ prefN Y := mem_prefN.mpr ⟨w, hw, hl, rfl⟩
      obtain ⟨a, ha, hae⟩ := mem_ofList.mp (hsubL hx)
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
      rw [← List.getD_eq_getElem _ 0 hu] at hae
      refine ⟨u, (hU u).mpr ⟨hu, by rw [hae]; exact hx⟩, ?_⟩
      rw [hM, patMask_mkMasks_testBit rfl hval]
      exact ⟨hu, hdig hae⟩
  have hroot' : ecNode (patMask M (2 ^ N - 1)) (fun P => patOk n (t + 1) P && noHit R P) 0
      (2 ^ N - 1) root = true := hroot
  obtain ⟨m, hm, hmU⟩ := ec_split hnc hhit (ecInv_root fun i hi => ((hU i).mp hi).1) hroot' hsub
  refine ⟨m, hm, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp (hsubL hx)
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    have huU : u ∈ U := (hU u).mpr ⟨hu, by rw [List.getD_eq_getElem _ _ hu]; exact hx⟩
    refine mem_ofList.mpr ⟨_, (mem_filterBits L m _).mpr ⟨u, hu, (hmU u).mp huU, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hu]
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hx
    obtain ⟨u, hu, hmu, rfl⟩ := (mem_filterBits L m a).mp ha
    exact ((hU u).mp ((hmU u).mpr hmu)).2

end MdsQ9.Chain
