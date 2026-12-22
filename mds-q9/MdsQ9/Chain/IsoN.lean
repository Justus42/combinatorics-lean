/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Step
public import MdsQ9.Chain.Reps7Ok

/-!
# Isomorphisms, linear codes and code equivalence for any length (stage 3 part 2)

* `psiRN`, `isoL`: the iso checker of `Iso.lean` for words of length `n + 1` and any number of
  words (`isoL_spec`, `dec_psiRN`).
* `sysShapeM`, `eq_of_linCodeM`, `linCode_subM`: a check matrix `[A | I_m]`; a word of
  `linCode H m` is determined by its first `10 − m` coordinates (for K5.3: `m = 6`, 6561 words).
* `mapLastN`, `piLastN`: a symbol permutation of the last coordinate.
* `mem_of_iso`: the image of a word list under a checked iso lies in a code that contains the
  shortening and the prefixes with their (permuted) colors.
* Code equivalence: `equivMap_comp`, `extMap_eq_equivMap`, `codeEquiv_of_iso`.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### Images of words of length `n` -/

/-- Coordinate `j` of the image of `d` (words of length `n`). -/
def psiEN (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (d j : ℕ) : ℕ :=
  (pi.getD j []).getD (dgt9 d (sig.getD j 0 % n)) 0 % 9

/-- The number of the image of `d` (first `j` coordinates). -/
def psiRN (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => psiRN n sig pi d j + 9 ^ j * psiEN n sig pi d j

theorem psiRN_eq (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (d j : ℕ) :
    psiRN n sig pi d j = ∑ i ∈ range j, 9 ^ i * psiEN n sig pi d i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [psiRN, ih, sum_range_succ]

theorem dec_psiRN (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (hs : isPermL n sig = true)
    (hp : ∀ j : Fin (n + 1), isPermL 8 (pi.getD j []) = true) (d : ℕ) :
    dec (n + 1) (psiRN (n + 1) sig pi d (n + 1)) =
      equivMap (permOf n sig hs) (fun j => permOf 8 (pi.getD j []) (hp j)) (dec (n + 1) d) := by
  funext j
  apply Fin.ext
  simp only [dec, psiRN_eq]
  rw [dgt9, digit_extract 9 j (n + 1) (psiEN (n + 1) sig pi d)
    (fun i _ => by unfold psiEN; exact Nat.mod_lt _ (by norm_num)) j.2]
  rfl

/-- `Dl[i] ↦ Y (Xl[i])` for all `i`. -/
def isoL (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (Y : ℕ → ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | d :: ds, x :: xs => psiRN n sig pi d n == Y x && isoL n sig pi Y ds xs
  | _, _ => false

theorem isoL_spec (n : ℕ) (sig : List ℕ) (pi : List (List ℕ)) (Y : ℕ → ℕ) :
    ∀ (Dl Xl : List ℕ), isoL n sig pi Y Dl Xl = true → Dl.length = Xl.length ∧
      ∀ i < Dl.length, psiRN n sig pi (Dl.getD i 0) n = Y (Xl.getD i 0) := by
  intro Dl
  induction Dl with
  | nil => intro Xl h; cases Xl <;> simp_all [isoL]
  | cons d ds ih =>
    intro Xl h
    cases Xl with
    | nil => simp [isoL] at h
    | cons x xs =>
      simp only [isoL, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, hi⟩ := ih xs h.2
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using hi i (by simpa using hi')

/-- Word `i` of `Dl` has first coordinates (base `K`) equal to `i`. -/
def idxChk (K : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, d :: ds => d % K == i && idxChk K (i + 1) ds

theorem idxChk_spec (K : ℕ) :
    ∀ (Dl : List ℕ) (i0 : ℕ), idxChk K i0 Dl = true → ∀ i < Dl.length, Dl.getD i 0 % K = i0 + i := by
  intro Dl
  induction Dl with
  | nil => intro _ _ i hi; simp at hi
  | cons d ds ih =>
    intro i0 h i hi
    simp only [idxChk, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (i0 + 1) h.2 i (by simpa using hi)
      simpa [show i0 + (i + 1) = i0 + 1 + i by omega] using this

/-! ### Linear codes with check matrix `[A | I_m]` -/

/-- Shape of the check matrix: the last `m` columns are the identity. -/
def sysShapeM (H : List (List ℕ)) (m : ℕ) : Prop :=
  ∀ r < m, ∀ j : Fin 10, 10 - m ≤ (j : ℕ) → hEntry H r j = if (j : ℕ) = 10 - m + r then (1, 0) else 0

theorem eq_of_linCodeM {H : List (List ℕ)} {m : ℕ} (hm : m ≤ 10) (hH : sysShapeM H m)
    {c c' : Fin 10 → Fin 9} (hc : c ∈ linCode H m) (hc' : c' ∈ linCode H m)
    (h : ∀ j : Fin 10, (j : ℕ) < 10 - m → c j = c' j) : c = c' := by
  simp only [linCode, mem_filter, mem_univ, true_and] at hc hc'
  funext k
  by_cases hk : (k : ℕ) < 10 - m
  · exact h k hk
  have hr : (k : ℕ) - (10 - m) < m := by omega
  have hs := congrArg₂ (· - ·) (hc _ hr) (hc' _ hr)
  simp only [sub_zero, ← sum_sub_distrib] at hs
  rw [sum_eq_single k] at hs
  · rw [hH _ hr k (by omega), ite_eq_left (by omega), mulF_one, mulF_one, sub_eq_zero] at hs
    exact toF_injective hs
  · intro j _ hj
    by_cases hj3 : (j : ℕ) < 10 - m
    · rw [h j hj3, sub_self]
    · rw [hH _ hr j (by omega), ite_eq_right (fun h => hj (Fin.ext (by omega))),
        mulF_zero_left, mulF_zero_left, sub_self]
  · simp

theorem dgt9_mod_pow (x k j : ℕ) (hj : j < k) : dgt9 (x % 9 ^ k) j = dgt9 x j := by
  unfold dgt9
  obtain ⟨l, rfl⟩ : ∃ l, k = j + 1 + l := ⟨k - j - 1, by omega⟩
  rw [show 9 ^ (j + 1 + l) = 9 ^ j * (9 * 9 ^ l) by rw [pow_add, pow_succ]; ring,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- **`linCode H m` lies in the listed code.** -/
theorem linCode_subM {H : List (List ℕ)} {m : ℕ} (hm : m ≤ 10) (hH : sysShapeM H m) (Dl : List ℕ)
    (hD : ∀ i < 9 ^ (10 - m), dec 10 (Dl.getD i 0) ∈ linCode H m ∧
      (Dl.getD i 0) % 9 ^ (10 - m) = i) :
    ∀ c ∈ linCode H m, c = dec 10 (Dl.getD (enc c % 9 ^ (10 - m)) 0) := by
  intro c hc
  have hi : enc c % 9 ^ (10 - m) < 9 ^ (10 - m) := Nat.mod_lt _ (by positivity)
  obtain ⟨hmem, hmod⟩ := hD _ hi
  refine eq_of_linCodeM hm hH hc hmem fun j hj => ?_
  apply Fin.ext
  simp only [dec]
  rw [← dgt9_mod_pow _ _ _ hj, hmod, dgt9_mod_pow _ _ _ hj, dgt9_enc]

/-! ### The last coordinate -/

/-- Replacing the last symbol by its image under `τ`. -/
def mapLastN {n : ℕ} (τ : Equiv.Perm (Fin 9)) (y : Fin (n + 1) → Fin 9) : Fin (n + 1) → Fin 9 :=
  snocW (initW y) (τ (y (Fin.last n)))

theorem mapLastN_snocW {n : ℕ} (τ : Equiv.Perm (Fin 9)) (z : Fin n → Fin 9) (a : Fin 9) :
    mapLastN τ (snocW z a) = snocW z (τ a) := by
  rw [mapLastN, initW_snocW, snocW_last]

/-- The symbol permutations `π`, followed by `τ` in the last coordinate. -/
def piLastN {n : ℕ} (π : Fin (n + 1) → Equiv.Perm (Fin 9)) (τ : Equiv.Perm (Fin 9))
    (j : Fin (n + 1)) : Equiv.Perm (Fin 9) :=
  if j = Fin.last n then (π j).trans τ else π j

theorem equivMap_piLastN {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (π : Fin (n + 1) → Equiv.Perm (Fin 9))
    (τ : Equiv.Perm (Fin 9)) (c : Fin (n + 1) → Fin 9) :
    equivMap σ (piLastN π τ) c = mapLastN τ (equivMap σ π c) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [mapLastN, snocW_last]; simp [equivMap, piLastN]
  · have : (Fin.castSucc i : Fin (n + 1)) ≠ Fin.last n := Fin.castSucc_ne_last i
    simp only [equivMap, piLastN, this, ite_false, mapLastN]
    simp [snocW, initW, equivMap]

/-! ### The image of an iso lies in the code -/

/-- The word number `x` of `Y_g`: `x < NR` the representative word `x` (last symbol `0`), else
the candidate `x − NR` with its color as last symbol. -/
def ywN (n NR PR PW PG x : ℕ) : ℕ :=
  if x < NR then slotW PR 32 x else slotW PW 32 (x - NR) + 9 ^ n * slotW PG 4 (x - NR)

theorem mem_of_ywN {n : ℕ} {Y : Finset (Fin (n + 1) → Fin 9)} {NR N PR PW PG : ℕ}
    (τ : Equiv.Perm (Fin 9)) (hτ0 : τ 0 = 0)
    (hR : ∀ x < NR, slotW PR 32 x < 9 ^ n ∧ snocW (dec n (slotW PR 32 x)) 0 ∈ Y)
    (hW : ∀ v < N, slotW PW 32 v < 9 ^ n ∧ ∃ h : slotW PG 4 v < 9,
      snocW (dec n (slotW PW 32 v)) (τ ⟨slotW PG 4 v, h⟩) ∈ Y)
    {x : ℕ} (hx : x < NR + N) : mapLastN τ (dec (n + 1) (ywN n NR PR PW PG x)) ∈ Y := by
  unfold ywN
  by_cases hxR : x < NR
  · simp only [hxR, ite_true]
    obtain ⟨hlt, hmem⟩ := hR x hxR
    have := dec_snoc (n := n) hlt (show 0 < 9 by norm_num)
    rw [mul_zero, add_zero] at this
    rw [this, mapLastN_snocW]
    have h00 : (⟨0, by norm_num⟩ : Fin 9) = 0 := rfl
    rw [h00, hτ0]
    exact hmem
  · simp only [hxR, ite_false]
    obtain ⟨hlt, hg, hmem⟩ := hW (x - NR) (by omega)
    rw [dec_snoc hlt hg, mapLastN_snocW]
    exact hmem

/-! ### Code equivalence -/

theorem equivMap_comp {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (π₁ π₂ : Fin n → Equiv.Perm (Fin 9))
    (w : Fin n → Fin 9) :
    equivMap σ₁ π₁ (equivMap σ₂ π₂ w) =
      equivMap (σ₁.trans σ₂) (fun j => (π₂ (σ₁ j)).trans (π₁ j)) w := by
  funext j; simp [equivMap]

theorem equivMapInv_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    (w : Fin n → Fin 9) : equivMapInv σ π (equivMap σ π w) = w := by
  funext i; simp [equivMap, equivMapInv]

theorem equivMapInv_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) :
    equivMapInv σ π = equivMap σ.symm (fun i => (π (σ.symm i)).symm) := rfl

/-- The coordinate permutation `σ` extended by the last coordinate. -/
def extPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)

theorem extMap_eq_equivMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) :
    extMap σ π = equivMap (extPerm σ) (fun j => Fin.lastCases 1 π j) := by
  funext w j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [extMap, equivMap, extPerm, snocW_last]
  · simp [extMap, equivMap, extPerm, snocW, initW]

/-- **Code equivalence from an iso.** If `Y' = W.image (extMap σ π)` and the word set `R` maps
injectively into `Y'` under `equivMap σI πI` with as many words as `Y'`, then `W` is equivalent
to `R` (`CodeEquiv W R`). -/
theorem codeEquiv_of_iso {n : ℕ} {W : Finset (Fin (n + 1) → Fin 9)} {R : Finset (Fin (n + 1) → Fin 9)}
    (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) (σI : Equiv.Perm (Fin (n + 1)))
    (πI : Fin (n + 1) → Equiv.Perm (Fin 9)) (hmap : ∀ c ∈ R, equivMap σI πI c ∈ W.image (extMap σ π))
    (hcard : W.card ≤ R.card) : CodeEquiv W R := by
  have hinj : Function.Injective (equivMap σI πI) := fun a b h => by
    rw [← equivMapInv_map σI πI a, h, equivMapInv_map]
  have hsub : R.image (equivMap σI πI) ⊆ W.image (extMap σ π) := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    exact hmap c hc
  have hcardW : (W.image (extMap σ π)).card = W.card :=
    card_image_of_injective _ (extMap_injective σ π)
  have heq : R.image (equivMap σI πI) = W.image (extMap σ π) :=
    eq_of_subset_of_card_le hsub (by rw [hcardW, card_image_of_injective _ hinj]; exact hcard)
  have hR : R = (W.image (extMap σ π)).image (equivMapInv σI πI) := by
    rw [← heq, image_image]
    ext c; simp [Function.comp_def, equivMapInv_map]
  rw [image_image] at hR
  refine ⟨σI.symm.trans (extPerm σ), fun j => ((Fin.lastCases 1 π (σI.symm j) :
    Equiv.Perm (Fin 9))).trans ((πI (σI.symm j)).symm), hR.trans ?_⟩
  congr 1
  funext w
  simp only [Function.comp_apply]
  rw [extMap_eq_equivMap, equivMapInv_eq, equivMap_comp]
  rfl

/-! ### Representatives are codes -/

theorem isCode_ofListN (n d : ℕ) (hd : 1 ≤ d) (R : List ℕ)
    (hp : R.Pairwise fun a b => agr n a b + d ≤ n) : IsCode (ofList n R) R.length d := by
  have hne : ∀ a b, agr n a b + d ≤ n → dec n a ≠ dec n b := by
    intro a b h he
    have := hammingDist_dec_add_agr n a b
    rw [he, hammingDist_self] at this
    omega
  refine ⟨?_, ?_⟩
  · unfold ofList
    rw [List.toFinset_card_of_nodup, List.length_map]
    exact List.pairwise_map.mpr (hp.imp fun h => hne _ _ h)
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_ofList.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_ofList.mp hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    have h1 : agr n a b + d ≤ n := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hij : i ≠ j := fun h => hab (by subst h; rfl)
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact List.pairwise_iff_getElem.mp hp i j hi hj h
      · rw [agr_comm]; exact List.pairwise_iff_getElem.mp hp j i hj hi h
    have := hammingDist_dec_add_agr n a b
    omega

end MdsQ9.Chain
