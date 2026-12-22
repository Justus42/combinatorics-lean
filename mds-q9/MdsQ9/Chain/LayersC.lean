/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Closed
public import MdsQ9.Chain.LayersEquiv

/-!
# The union and layer steps with closed children (stage 4, part 2)

`union_sols` and `layers_iso` of `MdsQ9/Chain/Layers.lean` check each child of the root by one
run of `ecRun`, with fixed conflict masks and, in the union step, the admissibility test
`noHit R P` (a scan over all words of `R` per node). For the chains of K6.2 three things change:

* each child of the root only has to be closed (`ECClosed`, `MdsQ9/Chain/Closed.lean`), so a
  chain can be checked in segments;
* the conflict map `conf` is any map that never marks two vertices agreeing in fewer than
  `k` coordinates (`hconf`); `confMask` is one (`hconf_confMask`);
* the union step takes any admissibility test `okP` that implies `patOk` and `noHit R`; the test
  by masks, `noHitM` (the pattern mask over the words of `R` is `0`), is one (`noHit_of_noHitM`).

`maskChk_of_rows` checks the column masks with one kernel check per column, `isoL_append_of`
the isomorphism block by block.

The proofs are those of `Layers.lean` and `LayersEquiv.lean` with these hypotheses in place of the
fixed choices.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### Conflicts and admissibility -/

/-- The conflict masks `confMask` over the packed words never mark two vertices with fewer than
`k` agreements. -/
theorem hconf_confMask {n k : ℕ} {L : List ℕ} {PW : ℕ} (hPW : packChk 32 PW L = true)
    {Ts : List (List ℕ)} (hTs : tsOk n k Ts = true) :
    ∀ u < L.length, ∀ v < L.length, agr n (L.getD u 0) (L.getD v 0) < k →
      (confMask (mkMasks n L) (2 ^ L.length - 1) (slotW PW 32 u) Ts).testBit v = false := by
  intro u hu v _ hagr
  rw [packChk_spec 32 L PW hPW u hu]
  exact confMask_false hTs hagr

/-- No word of `R` hits `P`, tested by the column masks of `R`. -/
def noHitM (MR : List (List ℕ)) (fullR : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  patMask MR fullR P == 0

theorem noHit_of_noHitM {n k : ℕ} {R : List ℕ} {P : List (ℕ × ℕ)} (hP : patOk n k P = true)
    (h : noHitM (mkMasks n R) (2 ^ R.length - 1) P = true) : noHit R P = true := by
  simp only [noHitM, beq_iff_eq] at h
  simp only [noHit, List.all_eq_true, Bool.not_eq_true', List.all_eq_false, beq_iff_eq]
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ha
  by_contra hall
  push Not at hall
  have hbit := (patMask_mkMasks_testBit rfl (patOk_valid hP) v).mpr
    ⟨hv, fun p hp => by rw [List.getD_eq_getElem _ _ hv]; exact hall p hp⟩
  rw [h] at hbit
  simp at hbit

/-! ### Column masks, one theorem per column -/

/-- Bit `v` of the mask of digit `dgt9 x j` of column `j` is set, for every word `x` (number `v`)
of the list. -/
def bitChkRow (j : ℕ) (M : List (List ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | v, x :: L => (colMask M j (dgt9 x j)).testBit v && bitChkRow j M (v + 1) L

/-- The checks of `maskChk` without the bit check. -/
def maskShape (n N : ℕ) (M : List (List ℕ)) (L : List ℕ) : Bool :=
  L.length == N && M.length == n && M.all (fun row => row.length == 9) &&
    (List.range n).all (fun j => (List.range 9).all fun a => decide (colMask M j a < 2 ^ N) &&
      (List.range 9).all fun b => a == b || colMask M j a &&& colMask M j b == 0)

theorem bitChk_of_rows (n : ℕ) (M : List (List ℕ)) :
    ∀ (L : List ℕ) (v : ℕ), (∀ j < n, bitChkRow j M v L = true) → bitChk n M v L = true := by
  intro L
  induction L with
  | nil => intro v _; rfl
  | cons x L ih =>
    intro v h
    simp only [bitChk, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨fun j hj => ?_, ih (v + 1) fun j hj => ?_⟩
    · have := h j hj
      simp only [bitChkRow, Bool.and_eq_true] at this
      exact this.1
    · have := h j hj
      simp only [bitChkRow, Bool.and_eq_true] at this
      exact this.2

/-- `maskChk_spec` with the bit check split by columns (one kernel check per column: the check
of all columns at once keeps too much in the kernel for 11 664 words). -/
theorem maskChk_of_rows {n N : ℕ} {M : List (List ℕ)} {L : List ℕ} (h : maskShape n N M L = true)
    (hr : ∀ j < n, bitChkRow j M 0 L = true) : M = mkMasks n L := by
  refine maskChk_spec (N := N) ?_
  show maskShape n N M L && bitChk n M 0 L = true
  rw [h, bitChk_of_rows n M L 0 hr]
  rfl

/-! ### The isomorphism check in blocks -/

theorem isoL_append_of {n : ℕ} {sig : List ℕ} {pi : List (List ℕ)} {Y : ℕ → ℕ} :
    ∀ {D1 X1 D2 X2 : List ℕ}, isoL n sig pi Y D1 X1 = true → isoL n sig pi Y D2 X2 = true →
      isoL n sig pi Y (D1 ++ D2) (X1 ++ X2) = true := by
  intro D1
  induction D1 with
  | nil =>
    intro X1 D2 X2 h1 h2
    cases X1 with
    | nil => simpa using h2
    | cons _ _ => simp [isoL] at h1
  | cons d ds ih =>
    intro X1 D2 X2 h1 h2
    cases X1 with
    | nil => simp [isoL] at h1
    | cons x xs =>
      simp only [List.cons_append, isoL, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2 h2⟩

/-! ### The union step -/

/-- **The union step, closed children.** As `union_sols`, with any conflict map `conf`
(`hconf`), any admissibility test `okP` implying `patOk` and `noHit R` (`hok`), and closed
children of the root. -/
theorem union_solsC {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hcand : ∀ u : Fin n → Fin 9, (∀ a ∈ R, n - t ≤ hammingDist u (dec n a)) → enc u ∈ L)
    (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {conf : ℕ → ℕ}
    (hconf : ∀ u < L.length, ∀ v < L.length, agr n (L.getD u 0) (L.getD v 0) < t + 1 →
      (conf u).testBit v = false)
    {okP : List (ℕ × ℕ) → Bool}
    (hok : ∀ P, okP P = true → patOk n (t + 1) P = true ∧ noHit R P = true) {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) okP 0 (2 ^ L.length - 1) root = true)
    {sols : List ℕ}
    (hsub : ∀ i < root.2.length, ECClosed (patMask M (2 ^ L.length - 1)) conf okP sols
      (ecChild conf 0 (2 ^ L.length - 1) (root.2.getD i 0))) :
    ∃ m ∈ sols, prefN Y = ofList n (filterBits m L) := by
  set N := L.length with hNdef
  have hsubL := prefN_sub hY hsh hcand
  let U : Finset ℕ := (range N).filter fun i => dec n (L.getD i 0) ∈ prefN Y
  have hU : ∀ i, i ∈ U ↔ i < N ∧ dec n (L.getD i 0) ∈ prefN Y := fun i => by simp [U]
  have hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false := by
    intro u hu v hv huv
    rw [hU] at hu hv
    refine hconf u hu.1 v hv.1 ?_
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
  have hhit : ∀ P, okP P = true → ∃ u ∈ U, (patMask M (2 ^ N - 1) P).testBit u = true := by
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
      refine ⟨u, (hU u).mpr ⟨hu, by rw [hae]; exact hx⟩, ?_⟩
      rw [hM, patMask_mkMasks_testBit rfl hval]
      exact ⟨hu, hdig hae⟩
  obtain ⟨m, hm, hmU⟩ := ec_splitC hnc hhit (ecInv_root fun i hi => ((hU i).mp hi).1) hroot hsub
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

/-! ### The layer step -/

/-- **The layer step, closed children.** As `layers_iso`, with any conflict map `conf` (`hconf`)
and closed children of the root. -/
theorem layers_isoC {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1)) {R L : List ℕ} (hsh : shorten Y = ofList n R)
    (hL : prefN Y = ofList n L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {PW PR PG : ℕ} (hPW : packChk 32 PW L = true) (hPR : packChk 32 PR R = true)
    (hRlt : ∀ a ∈ R, a < 9 ^ n)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {conf : ℕ → ℕ}
    (hconf : ∀ u < L.length, ∀ v < L.length, agr n (L.getD u 0) (L.getD v 0) < t →
      (conf u).testBit v = false)
    {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (patOk n t) 0 (2 ^ L.length - 1) root = true)
    {layers : List ℕ}
    (hsub : ∀ i < root.2.length, ECClosed (patMask M (2 ^ L.length - 1)) conf (patOk n t) layers
      (ecChild conf 0 (2 ^ L.length - 1) (root.2.getD i 0)))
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
  choose! W hWY hWl hWi using exists_word hL
  let f : ℕ → Fin 9 := fun v => W v (Fin.last n)
  have hd2 : 2 ≤ n - t + 1 := by omega
  have hWuniq : ∀ v < N, ∀ w ∈ Y, initW w = dec n (L.getD v 0) → w = W v := fun v hv w hw h =>
    eq_of_initW hY hd2 hw (hWY v hv) (by rw [h, hWi v hv])
  have hW : ∀ v < N, snocW (dec n (L.getD v 0)) (f v) = W v := by
    intro v hv; rw [← hWi v hv, snocW_initW]
  have hcls : ∀ v < N, ∃ m ∈ layers, ∀ w, (w < N ∧ f w = f v) ↔ m.testBit w = true := by
    intro v0 hv0
    set c := f v0
    have hc0 : c ≠ 0 := hWl v0 hv0
    let U : Finset ℕ := (range N).filter fun w => f w = c
    have hU : ∀ w, w ∈ U ↔ w < N ∧ f w = c := fun w => by simp [U]
    have hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (conf u).testBit v = false := by
      intro u hu v hv huv
      rw [hU] at hu hv
      refine hconf u hu.1 v hv.1 ?_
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
    obtain ⟨m, hm, hmU⟩ := ec_splitC hnc hhit
      (ecInv_root fun i hi => by rw [hU] at hi; exact hi.1) hroot hsub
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

/-- **The layer step gives the code class**, closed children (as `equiv_of_layersN`). -/
theorem equiv_of_layersC {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1))
    (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) {R L : List ℕ}
    (hsh : shorten (Y.image (extMap σ π)) = ofList n R)
    (hL : prefN (Y.image (extMap σ π)) = ofList n L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {PW PR PG : ℕ} (hPW : packChk 32 PW L = true) (hPR : packChk 32 PR R = true)
    (hRlt : ∀ a ∈ R, a < 9 ^ n)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {conf : ℕ → ℕ}
    (hconf : ∀ u < L.length, ∀ v < L.length, agr n (L.getD u 0) (L.getD v 0) < t →
      (conf u).testBit v = false)
    {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (patOk n t) 0 (2 ^ L.length - 1) root = true)
    {layers : List ℕ}
    (hsub : ∀ i < root.2.length, ECClosed (patMask M (2 ^ L.length - 1)) conf (patOk n t) layers
      (ecChild conf 0 (2 ^ L.length - 1) (root.2.getD i 0)))
    (hpb : partBase layers L.length = true) (hpc : partCol layers PG L.length = true)
    {sig : List ℕ} {pi : List (List ℕ)} (hsig : isPermL n sig = true)
    (hpi : ∀ j : Fin (n + 1), isPermL 8 (pi.getD j []) = true) {D Xl : List ℕ}
    (hiso : isoL (n + 1) sig pi (ywN n R.length PR PW PG) D Xl = true)
    (hXl : Xl.all (fun x => decide (x < R.length + L.length)) = true)
    (hcard : Y.card ≤ (ofList (n + 1) D).card) :
    CodeEquiv Y (ofList (n + 1) D) := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (t + 1)) (n - t + 1) := isCode_extMap σ π hY
  obtain ⟨τ, hτ⟩ := layers_isoC htn hY2 hsh hL hnd hlt hPW hPR hRlt hM hconf hroot hsub
    hpb hpc hsig hpi hiso hXl
  refine codeEquiv_of_iso σ π (permOf n sig hsig)
    (piLastN (fun j => permOf 8 (pi.getD j []) (hpi j)) τ) (fun c hc => ?_) hcard
  obtain ⟨d, hd, rfl⟩ := mem_ofList.mp hc
  exact hτ d hd

end MdsQ9.Chain
