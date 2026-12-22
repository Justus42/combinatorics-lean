/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Reps6Ok
public import MdsQ9.Cert.K5.C00
public import MdsQ9.Cert.K5.C02
public import MdsQ9.Cert.K5.C04
public import MdsQ9.Cert.K5.C05
public import MdsQ9.Cert.K5.C06
public import MdsQ9.Cert.K5.C07
public import MdsQ9.Cert.K5.C08
public import MdsQ9.Cert.K5.C09
public import MdsQ9.Cert.K5.C10
public import MdsQ9.Cert.K5.C11
public import MdsQ9.Cert.K5.C12
public import MdsQ9.Cert.K5.C13
public import MdsQ9.Cert.K5.C14
public import MdsQ9.Cert.K5.U03
public import MdsQ9.Cert.K5.S0
public import MdsQ9.Cert.K5.S1
public import MdsQ9.Cert.K5.I3
public import MdsQ9.Radius.Main

/-!
# Step K5 under B6: no `(11, 9^5, 7)_9` code

Chain `MDS_Q9_REST_OPUS.md`, step K5, hypothesis **B6**: every code of length 8 with 81 words and
minimum distance 7 is equivalent to one of the 15 representatives `rep6 p` (`n08k2-01 … 15`).

* `equiv_t3_of_B6` (K5.1): every `(9, 9^3, 7)` code is equivalent to `n09k3-01` (`rep3`).
  Proof: shorten to `X ≅ rep6 p` (B6) and move the code so that `X = rep6 p`. The 648 prefixes
  of the words with last symbol `≠ 0` are candidates of `rep6 p` (`Cert/K5/C<pp>`); 13 species
  have fewer than 648. For `n08k2-04` a pattern of 3 columns missed by the representative is hit
  by no candidate (`Cert/K5/U03`, OA property). For `n08k2-02` the prefixes are one of two sets
  of 648 candidates (`Cert/K5/U01`); in each, the words of every layer (last symbol `c ≠ 0`) form
  one of 8 listed sets (`Cert/K5/S0`, `S1`), so the code is determined up to the symbols of the
  last coordinate and is the image of `n09k3-01`.
* `radius_t4_of_B6` (K5.2 + K5.3): every `(10, 9^4, 7)` code is equivalent to `n10k4-01`, which
  has covering radius `≤ 5` (`radius_n10k4`): shorten to `rep3`, all 5832 candidates are the
  prefixes (`Cert/K5/C3`), the layers are listed (`Cert/K5/L3`, `L3s*`) and give the image of
  `linCode K53.H 6` (`Cert/K5/I3`).
* `no_code_t5_of_B6`: hence (radius ⇒ no extension) there is no `(11, 9^5, 7)` code.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- `rep3` has 729 words. -/
theorem rep3_asc : ascB (fun x => x) rep3W = true := by decide +kernel

theorem rep3_lt : ∀ a ∈ rep3W, a < 9 ^ 9 := by decide +kernel

theorem card_rep3 : rep3.card = 729 :=
  (card_ofList (nodup_of_ascB _ rep3_asc) rep3_lt).trans (by decide +kernel)

theorem lt_of_all {L : List ℕ} {n : ℕ} (h : L.all (fun a => decide (a < 9 ^ n)) = true) :
    ∀ a ∈ L, a < 9 ^ n := fun a ha => by simpa using List.all_eq_true.mp h a ha

/-- K5.1 for one listed set of 648 prefixes: the layers give the equivalence to `rep3`. -/
theorem equiv_of_layers {Y : Finset (Fin 9 → Fin 9)} (hY : IsCode Y (9 ^ 3) 7)
    (σ : Equiv.Perm (Fin 8)) (π : Fin 8 → Equiv.Perm (Fin 9)) {R L : List ℕ}
    (hsh : shorten (Y.image (extMap σ π)) = ofList 8 R)
    (hL : prefN (Y.image (extMap σ π)) = ofList 8 L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ 8)
    {PW PR PG : ℕ} (hPW : packChk 32 PW L = true) (hPR : packChk 32 PR R = true)
    (hRlt : ∀ a ∈ R, a < 9 ^ 8)
    {M : List (List ℕ)} (hM : M = mkMasks 8 L) {Ts : List (List ℕ)} (hTs : tsOk 8 2 Ts = true)
    {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (patOk 8 2) 0 (2 ^ L.length - 1) root = true)
    {layers : List ℕ}
    (hsub : ∀ i < root.2.length, ∃ (f : ℕ) (cs : List ECRec),
      ecRun (patMask M (2 ^ L.length - 1))
        (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) (patOk 8 2) layers f cs
        [ecChild (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) 0 (2 ^ L.length - 1)
          (root.2.getD i 0)] = true)
    (hpb : partBase layers L.length = true) (hpc : partCol layers PG L.length = true)
    {sig : List ℕ} {pi : List (List ℕ)} (hsig : isPermL 8 sig = true)
    (hpi : ∀ j : Fin 9, isPermL 8 (pi.getD j []) = true) {Xl : List ℕ}
    (hiso : isoL 9 sig pi (ywN 8 R.length PR PW PG) rep3W Xl = true)
    (hXl : Xl.all (fun x => decide (x < R.length + L.length)) = true) :
    CodeEquiv Y rep3 := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (2 + 1)) (8 - 2 + 1) := isCode_extMap σ π hY
  obtain ⟨τ, hτ⟩ := layers_iso (by norm_num) hY2 hsh hL hnd hlt hPW hPR hRlt hM hTs hroot hsub
    hpb hpc hsig hpi hiso hXl
  refine codeEquiv_of_iso σ π (permOf 8 sig hsig)
    (piLastN (fun j => permOf 8 (pi.getD j []) (hpi j)) τ) (fun c hc => ?_) (by rw [hY.1, card_rep3]; norm_num)
  obtain ⟨d, hd, rfl⟩ := mem_ofList.mp hc
  exact hτ d hd

open Cert.K5 in
/-- K5.1 for the species `n08k2-02`. -/
theorem equiv_desarg {Y : Finset (Fin 9 → Fin 9)} (hY : IsCode Y (9 ^ 3) 7)
    (σ : Equiv.Perm (Fin 8)) (π : Fin 8 → Equiv.Perm (Fin 9))
    (hsh : shorten (Y.image (extMap σ π)) = ofList 8 rep6W01) : CodeEquiv Y rep3 := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (2 + 1)) (8 - 2 + 1) := isCode_extMap σ π hY
  have hnd := nodup_of_ascB _ C01.nd
  have hlt := lt_of_all C01.lt
  obtain ⟨m, hm, hL⟩ := union_sols (by norm_num) hY2 hsh C01.cand hnd hlt U01.hPW U01.hM U01.hTs
    U01.hroot U01.hsub
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [← List.getD_eq_getElem _ 0 hi] at hL
  rw [show U01.sols.length = 2 from rfl] at hi
  interval_cases i
  · rw [S0.hLw] at hL
    have hsl : S0.Lw.Sublist C01.L := by rw [← S0.hLw]; exact filterBits_sublist _ _
    exact equiv_of_layers hY σ π hsh hL (hsl.nodup hnd) (fun a ha => hlt a (hsl.subset ha))
      S0.hPW S0.hPR S0.hRlt S0.hM S0.hTs S0.hroot S0.hsub S0.hpb S0.hpc S0.hsig S0.hpi S0.hiso
      S0.hXl
  · rw [S1.hLw] at hL
    have hsl : S1.Lw.Sublist C01.L := by rw [← S1.hLw]; exact filterBits_sublist _ _
    exact equiv_of_layers hY σ π hsh hL (hsl.nodup hnd) (fun a ha => hlt a (hsl.subset ha))
      S1.hPW S1.hPR S1.hRlt S1.hM S1.hTs S1.hroot S1.hsub S1.hpb S1.hpc S1.hsig S1.hpi S1.hiso
      S1.hXl

open Cert.K5 in
/-- K5.1 for the species `n08k2-04`: no code. -/
theorem no_dual {Y : Finset (Fin 9 → Fin 9)} (hY : IsCode Y (9 ^ (2 + 1)) (8 - 2 + 1))
    (hsh : shorten Y = ofList 8 rep6W03) : False := by
  obtain ⟨m, hm, -⟩ := union_sols (by norm_num) hY hsh C03.cand (nodup_of_ascB _ C03.nd)
    (lt_of_all C03.lt) U03.hPW U03.hM U03.hTs U03.hroot U03.hsub
  exact List.not_mem_nil hm

/-- **K5.1 under B6**: every `(9, 9^3, 7)_9` code is equivalent to `n09k3-01`. -/
theorem equiv_t3_of_B6
    (hB6 : ∀ X : Finset (Fin 8 → Fin 9), IsCode X 81 7 → ∃ p < 15, CodeEquiv X (rep6 p)) :
    ∀ Y : Finset (Fin 9 → Fin 9), IsCode Y (9 ^ 3) 7 → CodeEquiv Y rep3 := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (2 + 1)) (8 - 2 + 1) := hY
  obtain ⟨p, hp, σ, π, hrep⟩ := hB6 (shorten Y) (isCode_shorten hY' (by norm_num))
  have hsh : shorten (Y.image (extMap σ π)) = rep6 p := by
    rw [shorten_image_ext, hrep]; rfl
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (2 + 1)) (8 - 2 + 1) := isCode_extMap σ π hY
  interval_cases p
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C00.cand
      (by rw [Cert.K5.C00.len]; norm_num)).elim
  · exact equiv_desarg hY σ π hsh
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C02.cand
      (by rw [Cert.K5.C02.len]; norm_num)).elim
  · exact (no_dual hY2 hsh).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C04.cand
      (by rw [Cert.K5.C04.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C05.cand
      (by rw [Cert.K5.C05.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C06.cand
      (by rw [Cert.K5.C06.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C07.cand
      (by rw [Cert.K5.C07.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C08.cand
      (by rw [Cert.K5.C08.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C09.cand
      (by rw [Cert.K5.C09.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C10.cand
      (by rw [Cert.K5.C10.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C11.cand
      (by rw [Cert.K5.C11.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C12.cand
      (by rw [Cert.K5.C12.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C13.cand
      (by rw [Cert.K5.C13.len]; norm_num)).elim
  · exact (no_speciesN hY2 (by norm_num) hsh Cert.K5.C14.cand
      (by rw [Cert.K5.C14.len]; norm_num)).elim

open Cert.K5 in
theorem hD_K53 : ∀ i < 9 ^ (10 - 6), dec 10 (L3.Dl.getD i 0) ∈ linCode Radius.K53.H 6 ∧
    (L3.Dl.getD i 0) % 9 ^ (10 - 6) = i := by
  intro i hi
  have hi' : i < L3.Dl.length := by rw [L3.hDlen]; exact hi
  refine ⟨?_, by simpa using idxChk_spec 6561 L3.Dl 0 L3.hidx i hi'⟩
  have h := List.all_eq_true.mp L3.hsyn (L3.Dl.getD i 0)
    (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _)
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact mem_linCode_of_syn h

open Cert.K5 in
/-- K5.2 + K5.3 for a `(10, 9^4, 7)` code whose shortening is `rep3`. -/
theorem radius_t4_rep3 {Y : Finset (Fin 10 → Fin 9)} (hY : IsCode Y (9 ^ (3 + 1)) (9 - 3 + 1))
    (hsh : shorten Y = ofList 9 rep3W) : ∀ u, ∃ y ∈ Y, hammingDist u y ≤ 5 := by
  have hnd := nodup_of_ascB _ C3.nd
  have hlt := lt_of_all C3.lt
  have hL : prefN Y = ofList 9 C3.L :=
    eq_of_subset_of_card_le (prefN_sub hY hsh C3.cand)
      (by rw [card_prefN hY (by norm_num), card_ofList hnd hlt, C3.len]; norm_num)
  obtain ⟨τ, hτ⟩ := layers_iso (by norm_num) hY hsh hL hnd hlt L3.hPW L3.hPR L3.hRlt L3.hM L3.hTs
    L3.hroot L3.hsub L3.hpb L3.hpc L3.hsig L3.hpi L3.hiso L3.hXl
  refine radius_image (permOf 9 L3.sig L3.hsig)
    (piLastN (fun j => permOf 8 (L3.pi.getD j []) (L3.hpi j)) τ) (fun c hc => ?_)
    Radius.radius_n10k4
  rw [linCode_subM (by norm_num) L3.hsys L3.Dl hD_K53 c hc]
  refine hτ _ ?_
  rw [List.getD_eq_getElem _ _ (by rw [L3.hDlen]; exact Nat.mod_lt _ (by norm_num))]
  exact List.getElem_mem _

/-- **K5.2 + K5.3 under B6**: every `(10, 9^4, 7)_9` code has covering radius at most 5. -/
theorem radius_t4_of_B6
    (hB6 : ∀ X : Finset (Fin 8 → Fin 9), IsCode X 81 7 → ∃ p < 15, CodeEquiv X (rep6 p)) :
    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 4) 7 →
      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 5 := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (3 + 1)) (9 - 3 + 1) := hY
  obtain ⟨σ, π, hrep⟩ := equiv_t3_of_B6 hB6 (shorten Y) (isCode_shorten hY' (by norm_num))
  have hsh : shorten (Y.image (extMap σ π)) = ofList 9 rep3W := by
    rw [shorten_image_ext]; exact hrep.symm
  exact radius_of_extMap σ π (radius_t4_rep3 (isCode_extMap σ π hY') hsh)

/-- **K5 under B6**: there is no `(11, 9^5, 7)_9` code. -/
theorem no_code_t5_of_B6
    (hB6 : ∀ X : Finset (Fin 8 → Fin 9), IsCode X 81 7 → ∃ p < 15, CodeEquiv X (rep6 p)) :
    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 5) 7 :=
  fun C => no_code_of_radius (n := 10) (t := 4) (by norm_num)
    (fun Y hY => radius_t4_of_B6 hB6 Y hY) C

end MdsQ9.Chain
