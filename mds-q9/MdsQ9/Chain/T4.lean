/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Cert.K4.Iso
public import MdsQ9.Cert.K4.C01
public import MdsQ9.Cert.K4.C02
public import MdsQ9.Cert.K4.C03
public import MdsQ9.Cert.K4.C04
public import MdsQ9.Cert.K4.C05
public import MdsQ9.Cert.K4.C06
public import MdsQ9.Cert.K4.C07
public import MdsQ9.Cert.K4.C08
public import MdsQ9.Cert.K4.C09
public import MdsQ9.Cert.K4.C10
public import MdsQ9.Radius.Main

/-!
# K4: no `(11, 9^4, 8)_9` code, under the classification of 7-MOLS(9)

Chain of Nr. 317 (`MDS_Q9_T7_OPUS.md`, step K4), hypothesis **B7**: every code of length 9 with
81 words and minimum distance 8 is equivalent (`CodeEquiv`) to one of the 11 representatives
`rep7 p` (the 11 species of 7-MOLS(9), data set `n09k2-01 … n09k2-11`).

* `radius_t3_of_B7`: every `(10, 9^3, 8)` code has covering radius at most 6.
  Proof: shorten to `X ≅ rep7 p` (B7) and move the code so that `X = rep7 p` (invariance). The
  648 prefixes of the words with last symbol `≠ 0` are candidates of `rep7 p` (layer lemma);
  for `p ≠ 0` there are fewer than 648 candidates (K4.1). For `p = 0` (`n09k2-01`) the prefixes
  are all 648 candidates; the last symbols are forced up to a permutation `π̂` of the symbols
  `1..8` (coloring checker), and the code then contains the image of `n10k3-01 = linCode K42.H 7`
  under a certified equivalence (iso checker), whose covering radius is 6 (K4.2,
  `Radius.radius_n10k3`).
* `no_code_t4_of_B7`: hence (radius ⇒ no extension) there is no `(11, 9^4, 8)` code.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- The prefixes of the words with last symbol `≠ 0`. -/
def pref (Y : Finset (Fin 10 → Fin 9)) : Finset (Fin 9 → Fin 9) :=
  (Y.filter fun w => w (Fin.last 9) ≠ 0).image initW

theorem card_pref {Y : Finset (Fin 10 → Fin 9)} (hY : IsCode Y (9 ^ 3) 8) :
    (pref Y).card = 648 := by
  have hY' : IsCode Y (9 ^ (2 + 1)) (9 - 2 + 1) := hY
  have h0 := card_layer hY' (by norm_num) 0
  have hsum := card_filter_add_card_filter_not (s := Y) (fun w => w (Fin.last 9) = 0)
  rw [h0, hY.1] at hsum
  unfold pref
  rw [card_image_of_injOn]
  · simp only [ne_eq]; omega
  intro x hx y hy hxy
  by_contra hne
  have h1 := hY.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
  rw [hammingDist_last, show initW x = initW y from hxy, hammingDist_self] at h1
  split_ifs at h1 <;> omega

theorem pref_sub {Y : Finset (Fin 10 → Fin 9)} (hY : IsCode Y (9 ^ 3) 8) {R L : List ℕ}
    (hsh : shorten Y = ofList 9 R)
    (hcand : ∀ u : Fin 9 → Fin 9, (∀ a ∈ R, 7 ≤ hammingDist u (dec 9 a)) → enc u ∈ L) :
    pref Y ⊆ ofList 9 L := by
  intro c hc
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
  obtain ⟨hwY, hl⟩ := mem_filter.mp hw
  have hY' : IsCode Y (9 ^ (2 + 1)) (9 - 2 + 1) := hY
  refine enc_mem_ofList (hcand _ fun a ha => ?_)
  have := far_of_layer hY' hwY hl (dec 9 a) (by rw [hsh]; exact mem_ofList.mpr ⟨a, ha, rfl⟩)
  simpa using this

theorem no_species {Y : Finset (Fin 10 → Fin 9)} (hY : IsCode Y (9 ^ 3) 8) {R L : List ℕ}
    (hsh : shorten Y = ofList 9 R)
    (hcand : ∀ u : Fin 9 → Fin 9, (∀ a ∈ R, 7 ≤ hammingDist u (dec 9 a)) → enc u ∈ L)
    (hlen : L.length < 648) : False := by
  have := card_le_card (pref_sub hY hsh hcand)
  rw [card_pref hY] at this
  have := card_ofList_le 9 L
  omega

/-- Replacing the last symbol by its image under `τ`. -/
def mapLast (τ : Equiv.Perm (Fin 9)) (y : Fin 10 → Fin 9) : Fin 10 → Fin 9 :=
  snocW (initW y) (τ (y (Fin.last 9)))

theorem mapLast_snocW (τ : Equiv.Perm (Fin 9)) (z : Fin 9 → Fin 9) (a : Fin 9) :
    mapLast τ (snocW z a) = snocW z (τ a) := by
  rw [mapLast, initW_snocW, snocW_last]

/-- The symbol permutations `π`, followed by `τ` in the last coordinate. -/
def piLast (π : Fin 10 → Equiv.Perm (Fin 9)) (τ : Equiv.Perm (Fin 9)) (j : Fin 10) :
    Equiv.Perm (Fin 9) :=
  if j = Fin.last 9 then (π j).trans τ else π j

theorem equivMap_piLast (σ : Equiv.Perm (Fin 10)) (π : Fin 10 → Equiv.Perm (Fin 9))
    (τ : Equiv.Perm (Fin 9)) (c : Fin 10 → Fin 9) :
    equivMap σ (piLast π τ) c = mapLast τ (equivMap σ π c) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [mapLast, snocW_last]; simp [equivMap, piLast]
  · have : (Fin.castSucc i : Fin 10) ≠ Fin.last 9 := Fin.castSucc_ne_last i
    simp only [equivMap, piLast, this, ite_false, mapLast]
    simp [snocW, initW, equivMap]

open Cert.K4 in
theorem hD_K42 : ∀ i < 729, dec 10 (Iso.Dl.getD i 0) ∈ linCode Radius.K42.H 7 ∧
    (Iso.Dl.getD i 0) % 729 = i := fun i hi =>
  ⟨Iso.hlin i hi, by
    simpa using (isoChk_spec Iso.sig Iso.pi Iso.Yw Iso.Dl Iso.Xl 0 Iso.hiso i (Nat.zero_le _) hi).1⟩

open Cert.K4 in
/-- **`linCode K42.H 7` is the class `n10k3-01`** of the data set (its word list `Iso.Dl`). -/
theorem linCode_K42_eq : linCode Radius.K42.H 7 = ofList 10 Iso.Dl := by
  ext c
  constructor
  · intro hc
    rw [linCode_sub Iso.hsys Iso.Dl hD_K42 c hc]
    refine mem_ofList.mpr ⟨_, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ (by rw [Iso.hDlen]; exact Nat.mod_lt _ (by norm_num))]
    exact List.getElem_mem _
  · intro hc
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (hD_K42 i (by rw [Iso.hDlen] at hi; exact hi)).1
    rwa [List.getD_eq_getElem _ _ hi] at this

open Cert.K4 in
/-- The case `n09k2-01`. -/
theorem radius_desarg {Y : Finset (Fin 10 → Fin 9)} (hY : IsCode Y (9 ^ 3) 8)
    (hsh : shorten Y = ofList 9 rep7W00) : ∀ u, ∃ y ∈ Y, hammingDist u y ≤ 6 := by
  -- the prefixes are all 648 candidates
  have hsub := pref_sub hY hsh C00.cand
  have hP : pref Y = ofList 9 C00.L :=
    eq_of_subset_of_card_le hsub (by rw [card_pref hY]; have := card_ofList_le 9 C00.L; rw [C00.len] at this; omega)
  have hex : ∀ v < 648, ∃ w ∈ Y, w (Fin.last 9) ≠ 0 ∧ initW w = dec 9 (slotW Color.PW 32 v) := by
    intro v hv
    have : dec 9 (slotW Color.PW 32 v) ∈ pref Y := by
      rw [hP, Color.hPW v hv]
      refine mem_ofList.mpr ⟨_, ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ (by rw [C00.len]; exact hv)]
      exact List.getElem_mem _
    obtain ⟨w, hw, he⟩ := mem_image.mp this
    exact ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2, he⟩
  choose! W hWY hWl hWi using hex
  let f : ℕ → Fin 9 := fun v => W v (Fin.last 9)
  have hW : ∀ v < 648, snocW (dec 9 (slotW Color.PW 32 v)) (f v) = W v := by
    intro v hv; rw [← hWi v hv, snocW_initW]
  have hf0 : ∀ v < 648, f v ≠ 0 := hWl
  have hconf : ∀ v < 648, ∀ w < 648,
      confl (slotW Color.PW 32 v) (slotW Color.PW 32 w) = true → f v ≠ f w := by
    intro v hv w hw hc hfe
    simp only [confl, Bool.and_eq_true, Nat.ble_eq] at hc
    have hd := hammingDist_dec_add_agr 9 (slotW Color.PW 32 v) (slotW Color.PW 32 w)
    have hne : W v ≠ W w := by
      intro h
      have := congrArg initW h
      rw [hWi v hv, hWi w hw] at this
      rw [this, hammingDist_self] at hd
      omega
    have h8 := hY.2 _ (hWY v hv) _ (hWY w hw) hne
    rw [hammingDist_last, hWi v hv, hWi w hw] at h8
    have : W v (Fin.last 9) = W w (Fin.last 9) := hfe
    rw [this] at h8
    simp at h8
    omega
  have hfg := color_spec Color.hrb hf0 hconf Color.steps Color.hcol
  -- the permutation `π̂` of the symbols: `0 ↦ 0`, `k ↦ ρ k`
  let ρ := rho Color.rb f
  have hinj := rho_inj (f := f) Color.hrb hconf
  have hρ0 := rho_ne_zero Color.hrb hf0
  let hfun : Fin 9 → Fin 9 := fun x => if (x : ℕ) = 0 then 0 else ρ x
  have hhinj : Function.Injective hfun := by
    intro x y hxy
    simp only [hfun] at hxy
    have hx9 := x.2; have hy9 := y.2
    split_ifs at hxy with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hρ0 y (mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact absurd hxy (hρ0 x (mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Fin.ext (hinj x (mem_Icc.mpr ⟨by omega, by omega⟩) y
        (mem_Icc.mpr ⟨by omega, by omega⟩) hxy)
  let τ : Equiv.Perm (Fin 9) := Equiv.ofBijective hfun (Finite.injective_iff_bijective.mp hhinj)
  have hτ0 : τ 0 = 0 := by simp [τ, hfun]
  have hτ : ∀ v (hv : v < 648), τ ⟨slotW Color.PG 4 v, (Color.hPG v hv).2⟩ = f v := by
    intro v hv
    have h1 := (Color.hPG v hv).1
    simp only [τ, Equiv.ofBijective_apply, hfun]
    rw [ite_eq_right (by omega), hfg v hv]
  -- the equivalence `n10k3-01 → Y`
  let σ := permOf 9 Iso.sig Iso.hsig
  let π : Fin 10 → Equiv.Perm (Fin 9) := fun j => permOf 8 (Iso.pi.getD j []) (Iso.hpi j)
  have hmap : ∀ c ∈ linCode Radius.K42.H 7, equivMap σ (piLast π τ) c ∈ Y := by
    intro c hc
    have hspec := isoChk_spec Iso.sig Iso.pi Iso.Yw Iso.Dl Iso.Xl 0 Iso.hiso
    have hc' := linCode_sub Iso.hsys Iso.Dl hD_K42 c hc
    set i := enc c % 729
    have hi : i < 729 := Nat.mod_lt _ (by norm_num)
    have hpsi := (hspec i (Nat.zero_le _) hi).2
    simp only [Nat.sub_zero] at hpsi
    rw [equivMap_piLast, hc', ← dec_psiR, hpsi]
    have hx := Iso.hXl i hi
    set x := Iso.Xl.getD i 0
    unfold Iso.Yw
    by_cases hx81 : x < 81
    · rw [ite_eq_left hx81]
      have hlt := Iso.hPRlt x hx81
      have := dec_snoc (n := 9) hlt (show 0 < 9 by norm_num)
      rw [mul_zero, add_zero] at this
      rw [this, mapLast_snocW]
      have h00 : (⟨0, by norm_num⟩ : Fin 9) = 0 := rfl
      rw [h00, hτ0, ← mem_shorten, hsh, Iso.hPR x hx81]
      refine mem_ofList.mpr ⟨_, ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ (by rw [Iso.hR0]; exact hx81)]
      exact List.getElem_mem _
    · rw [ite_eq_right hx81]
      have hv : x - 81 < 648 := by omega
      rw [dec_snoc (Color.hPWlt _ hv) (Color.hPG _ hv).2, mapLast_snocW, hτ _ hv, hW _ hv]
      exact hWY _ hv
  exact radius_image σ (piLast π τ) hmap Radius.radius_n10k3

/-- **K4.2 under B7**: every `(10, 9^3, 8)_9` code has covering radius at most 6. -/
theorem radius_t3_of_B7
    (hB7 : ∀ X : Finset (Fin 9 → Fin 9), IsCode X 81 8 → ∃ p < 11, CodeEquiv X (rep7 p)) :
    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 3) 8 →
      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 6 := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (2 + 1)) (9 - 2 + 1) := hY
  obtain ⟨p, hp, σ, π, hrep⟩ := hB7 (shorten Y) (isCode_shorten hY' (by norm_num))
  have hsh : shorten (Y.image (extMap σ π)) = rep7 p := by
    rw [shorten_image_ext, hrep]; rfl
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ 3) 8 := isCode_extMap σ π hY
  apply radius_of_extMap σ π
  interval_cases p
  · exact radius_desarg hY2 hsh
  · exact (no_species hY2 hsh Cert.K4.C01.cand (by rw [Cert.K4.C01.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C02.cand (by rw [Cert.K4.C02.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C03.cand (by rw [Cert.K4.C03.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C04.cand (by rw [Cert.K4.C04.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C05.cand (by rw [Cert.K4.C05.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C06.cand (by rw [Cert.K4.C06.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C07.cand (by rw [Cert.K4.C07.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C08.cand (by rw [Cert.K4.C08.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C09.cand (by rw [Cert.K4.C09.len]; norm_num)).elim
  · exact (no_species hY2 hsh Cert.K4.C10.cand (by rw [Cert.K4.C10.len]; norm_num)).elim

/-- **K4 under B7**: there is no `(11, 9^4, 8)_9` code. -/
theorem no_code_t4_of_B7
    (hB7 : ∀ X : Finset (Fin 9 → Fin 9), IsCode X 81 8 → ∃ p < 11, CodeEquiv X (rep7 p)) :
    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 4) 8 :=
  fun C => no_code_of_radius (n := 10) (t := 3) (by norm_num)
    (fun Y hY => radius_t3_of_B7 hB7 Y hY) C

end MdsQ9.Chain
