/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Color
public import MdsQ9.Radius.Field

/-!
# Isomorphism certificates and the linear codes of length 10

* `permOf`: a permutation of `Fin (n + 1)` from a list of numbers, checked by `isPermL`.
* `psiR sig pi d 10`: the number of the image of the word `d` (length 10) under
  `w ↦ (pi_j (w_{sig_j}))_j`; `dec_psiR` identifies it with `equivMap`.
* `radius_image`: a covering-radius bound moves along an equivalence map into a code that
  contains the image.
* `isoChk`: checks, for a list `Dl` of the 729 words of a code ordered by their first three
  coordinates, that each image is `Y x` for the given index `x` (`isoChk_spec`).
* `eq_of_linCode`: for a check matrix `[A | I₇]` (the matrices of `Radius`), a word of
  `linCode H 7` is determined by its first three coordinates; with the list `Dl` inside the code
  this gives `linCode H 7 ⊆ ofList 10 Dl` (`linCode_sub`, building plan deviation 5 of the
  report of stages 1 + 2).
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-! ### Permutations from lists -/

/-- The map `i ↦ l_i mod (n + 1)`. -/
def lfun (n : ℕ) (l : List ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨l.getD i 0 % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- `lfun n l` is injective. -/
def isPermL (n : ℕ) (l : List ℕ) : Bool :=
  (List.range (n + 1)).all fun a => (List.range (n + 1)).all fun b =>
    l.getD a 0 % (n + 1) != l.getD b 0 % (n + 1) || a == b

theorem lfun_injective {n : ℕ} {l : List ℕ} (h : isPermL n l = true) :
    Function.Injective (lfun n l) := by
  intro a b hab
  simp only [isPermL, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  rcases h a a.2 b b.2 with h | h
  · exact absurd (congrArg Fin.val hab) h
  · exact Fin.ext h

/-- The permutation of a list. -/
noncomputable def permOf (n : ℕ) (l : List ℕ) (h : isPermL n l = true) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (lfun_injective h))

theorem permOf_apply (n : ℕ) (l : List ℕ) (h : isPermL n l = true) (i : Fin (n + 1)) :
    permOf n l h i = lfun n l i := rfl

/-! ### Images of words -/

/-- Coordinate `j` of the image of `d`. -/
def psiE (sig : List ℕ) (pi : List (List ℕ)) (d j : ℕ) : ℕ :=
  (pi.getD j []).getD (dgt9 d (sig.getD j 0 % 10)) 0 % 9

/-- The number of the image of `d` (first `j` coordinates). -/
def psiR (sig : List ℕ) (pi : List (List ℕ)) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => psiR sig pi d j + 9 ^ j * psiE sig pi d j

theorem psiR_eq (sig : List ℕ) (pi : List (List ℕ)) (d j : ℕ) :
    psiR sig pi d j = ∑ i ∈ range j, 9 ^ i * psiE sig pi d i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [psiR, ih, sum_range_succ]

theorem dec_psiR (sig : List ℕ) (pi : List (List ℕ)) (hs : isPermL 9 sig = true)
    (hp : ∀ j : Fin 10, isPermL 8 (pi.getD j []) = true) (d : ℕ) :
    dec 10 (psiR sig pi d 10) =
      equivMap (permOf 9 sig hs) (fun j => permOf 8 (pi.getD j []) (hp j)) (dec 10 d) := by
  funext j
  apply Fin.ext
  simp only [dec, psiR_eq]
  rw [dgt9, digit_extract 9 j 10 (psiE sig pi d)
    (fun i _ => by unfold psiE; exact Nat.mod_lt _ (by norm_num)) j.2]
  rfl

/-- **Radius along an equivalence map.** -/
theorem radius_image {n r : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9))
    {C Y : Finset (Fin n → Fin 9)} (hCY : ∀ c ∈ C, equivMap σ π c ∈ Y)
    (hC : ∀ u, ∃ c ∈ C, hammingDist u c ≤ r) : ∀ u, ∃ y ∈ Y, hammingDist u y ≤ r := by
  intro u
  obtain ⟨c, hc, hd⟩ := hC (equivMapInv σ π u)
  refine ⟨_, hCY c hc, ?_⟩
  rw [← equivMap_inv σ π u, hammingDist_equivMap]
  exact hd

/-! ### The iso checker -/

/-- `Dl` (words of length 10 ordered by their first three coordinates) is mapped onto the words
`Y x`, `x` from `Xl`. -/
def isoChk (sig : List ℕ) (pi : List (List ℕ)) (Y : ℕ → ℕ) : ℕ → List ℕ → List ℕ → Bool
  | i, [], [] => i == 729
  | i, d :: ds, x :: xs => d % 729 == i && psiR sig pi d 10 == Y x && isoChk sig pi Y (i + 1) ds xs
  | _, _, _ => false

theorem isoChk_spec (sig : List ℕ) (pi : List (List ℕ)) (Y : ℕ → ℕ) :
    ∀ (Dl Xl : List ℕ) (i0 : ℕ), isoChk sig pi Y i0 Dl Xl = true →
      ∀ i, i0 ≤ i → i < 729 → (Dl.getD (i - i0) 0) % 729 = i ∧
        psiR sig pi (Dl.getD (i - i0) 0) 10 = Y (Xl.getD (i - i0) 0) := by
  intro Dl
  induction Dl with
  | nil =>
    intro Xl i0 h i hi hi'
    cases Xl with
    | nil => simp only [isoChk, beq_iff_eq] at h; omega
    | cons _ _ => simp [isoChk] at h
  | cons d ds ih =>
    intro Xl i0 h i hi hi'
    cases Xl with
    | nil => simp [isoChk] at h
    | cons x xs =>
      simp only [isoChk, Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · have := ih xs (i0 + 1) h.2 i (by omega) hi'
        rw [show i - i0 = (i - (i0 + 1)) + 1 by omega]
        simpa using this
      · simpa using h.1

/-! ### Linear codes with check matrix `[A | I₇]` -/

theorem mulF_zero_left : ∀ x : F9, mulF 0 x = 0 := by decide

/-- Shape of the check matrix: the last 7 columns are the identity. -/
def sysShape (H : List (List ℕ)) : Prop :=
  ∀ r < 7, ∀ j : Fin 10, 3 ≤ (j : ℕ) → hEntry H r j = if (j : ℕ) = 3 + r then (1, 0) else 0

theorem eq_of_linCode {H : List (List ℕ)} (hH : sysShape H) {c c' : Fin 10 → Fin 9}
    (hc : c ∈ linCode H 7) (hc' : c' ∈ linCode H 7) (h3 : ∀ j : Fin 10, (j : ℕ) < 3 → c j = c' j) :
    c = c' := by
  simp only [linCode, mem_filter, mem_univ, true_and] at hc hc'
  funext k
  by_cases hk : (k : ℕ) < 3
  · exact h3 k hk
  have hr : (k : ℕ) - 3 < 7 := by omega
  have hs := congrArg₂ (· - ·) (hc _ hr) (hc' _ hr)
  simp only [sub_zero, ← sum_sub_distrib] at hs
  rw [sum_eq_single k] at hs
  · rw [hH _ hr k (by omega), ite_eq_left (by omega), mulF_one, mulF_one, sub_eq_zero] at hs
    exact toF_injective hs
  · intro j _ hj
    by_cases hj3 : (j : ℕ) < 3
    · rw [h3 j hj3, sub_self]
    · rw [hH _ hr j (by omega), ite_eq_right (fun h => hj (Fin.ext (by omega))),
        mulF_zero_left, mulF_zero_left, sub_self]
  · simp

theorem mem_linCode_of {H : List (List ℕ)} {m : ℕ} {c : Fin 10 → Fin 9}
    (h : ∀ r < m, ∑ j : Fin 10, mulF (hEntry H r j) (toF (c j)) = 0) : c ∈ linCode H m :=
  mem_filter.mpr ⟨mem_univ _, h⟩

/-! ### Syndromes in `Nat` arithmetic (symbol numbers `a + 3 b`) -/

/-- Sum of symbol numbers. -/
def addN (x y : ℕ) : ℕ := (x % 3 + y % 3) % 3 + 3 * ((x / 3 % 3 + y / 3 % 3) % 3)

/-- Product of symbol numbers (`i² = −1`). -/
def mulN (x y : ℕ) : ℕ :=
  (x % 3 * (y % 3) + 2 * (x / 3 % 3 * (y / 3 % 3))) % 3 +
    3 * ((x % 3 * (y / 3 % 3) + x / 3 % 3 * (y % 3)) % 3)

/-- Syndrome entry of the row `row` for the word number `d`, first `j` coordinates. -/
def synAux (row : List ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => addN (synAux row d j) (mulN (row.getD j 0) (dgt9 d j))

theorem decN_mod9 (n : ℕ) : decN n = decN (n % 9) := by
  have h1 : n % 9 % 3 = n % 3 := by omega
  have h2 : n % 9 / 3 % 3 = n / 3 % 3 := by omega
  simp only [decN, h1, h2]

theorem decN_addN (x y : ℕ) : decN (addN x y) = decN x + decN y := by
  have h1 : addN x y = addN (x % 9) (y % 9) := by simp only [addN]; omega
  rw [h1, decN_mod9 x, decN_mod9 y]
  have : ∀ a < 9, ∀ b < 9, decN (addN a b) = decN a + decN b := by decide
  exact this _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem decN_mulN (x y : ℕ) : decN (mulN x y) = mulF (decN x) (decN y) := by
  have hx1 : x % 9 % 3 = x % 3 := by omega
  have hx2 : x % 9 / 3 % 3 = x / 3 % 3 := by omega
  have hy1 : y % 9 % 3 = y % 3 := by omega
  have hy2 : y % 9 / 3 % 3 = y / 3 % 3 := by omega
  have h1 : mulN x y = mulN (x % 9) (y % 9) := by simp only [mulN, hx1, hx2, hy1, hy2]
  rw [h1, decN_mod9 x, decN_mod9 y]
  have : ∀ a < 9, ∀ b < 9, decN (mulN a b) = mulF (decN a) (decN b) := by decide
  exact this _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem decN_synAux (row : List ℕ) (d j : ℕ) :
    decN (synAux row d j) = ∑ i ∈ range j, mulF (decN (row.getD i 0)) (decN (dgt9 d i)) := by
  induction j with
  | zero => simp only [synAux, sum_range_zero]; decide
  | succ j ih => rw [synAux, decN_addN, decN_mulN, ih, sum_range_succ]

theorem mem_linCode_of_syn {H : List (List ℕ)} {m d : ℕ}
    (h : ∀ r < m, synAux (H.getD r []) d 10 = 0) : dec 10 d ∈ linCode H m := by
  refine mem_linCode_of fun r hr => ?_
  have := decN_synAux (H.getD r []) d 10
  rw [h r hr, ← Fin.sum_univ_eq_sum_range
    (fun i => mulF (decN ((H.getD r []).getD i 0)) (decN (dgt9 d i)))] at this
  rw [← show decN 0 = 0 from rfl, this]
  rfl

theorem dgt9_mod729 (x j : ℕ) (hj : j < 3) : dgt9 (x % 729) j = dgt9 x j := by
  unfold dgt9
  interval_cases j <;> simp <;> omega

/-- **`linCode H 7` lies in the listed code.** -/
theorem linCode_sub {H : List (List ℕ)} (hH : sysShape H) (Dl : List ℕ)
    (hD : ∀ i < 729, dec 10 (Dl.getD i 0) ∈ linCode H 7 ∧ (Dl.getD i 0) % 729 = i) :
    ∀ c ∈ linCode H 7, c = dec 10 (Dl.getD (enc c % 729) 0) := by
  intro c hc
  have hi : enc c % 729 < 729 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hmem, hmod⟩ := hD _ hi
  refine eq_of_linCode hH hc hmem fun j hj => ?_
  apply Fin.ext
  simp only [dec]
  rw [← dgt9_mod729 _ _ hj, hmod, dgt9_mod729 _ _ hj, dgt9_enc]

end MdsQ9.Chain
