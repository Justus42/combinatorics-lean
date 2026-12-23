/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.Mds

/-!
# Sanity check `q = 7`: the doubly extended Reed–Solomon codes over `ZMod 7`

For `k = m + 1 ≤ 8` the word of the coefficient vector `c : Fin k → ZMod 7` has, at the column
`j < 7`, the value `f(j)` of the polynomial `f = Σ cᵢ Xⁱ` of degree `< k`, and, at the column `7`
(the point at infinity), its coefficient `c (k - 1)` (`rsWord`). The `7 ^ k` words form an
orthogonal array of strength `k` and index 1 on `8 = q + 1` columns (`isOA_rsWord`).

Proof by interpolation, without enumeration: two distinct coefficient vectors `c ≠ c'` give the
nonzero polynomial `D = Σ (cᵢ - c'ᵢ) Xⁱ` of degree at most `m`. Its words agree at a finite column
`j` iff `j` is a root of `D`, so in at most `deg D` finite columns; if they also agree at infinity,
the coefficient of `Xᵐ` of `D` vanishes and `deg D ≤ m - 1`. In both cases they agree in at most
`m < k` columns (`card_agree_rsWord_lt`), and `isOA_of_card_of_agree` applies.

For `k = 3` this is the Miquelian Laguerre plane of order 7 in index-1 form; for `k = 4` it is an
orthogonal array of strength 4 with `q + 1 = 8` columns, so the bound `q + 1` of `no_oa_four` is
attained for `q = 7`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset Polynomial

/-- The entries of the word of the coefficient vector `c` in the doubly extended Reed–Solomon code
of dimension `m + 1` over `ZMod 7`: `Σ cᵢ jⁱ` at the columns `j < 7`, the leading coefficient at
column 7. -/
def rsVal (m : ℕ) (c : Fin (m + 1) → ZMod 7) (j : Fin 8) : ZMod 7 :=
  if j = 7 then c (Fin.last m) else ∑ i, c i * ((j : ℕ) : ZMod 7) ^ (i : ℕ)

/-- The word itself, over the alphabet `Fin 7` (identified with `ZMod 7` by `ZMod.finEquiv`). -/
def rsWord (m : ℕ) (c : Fin (m + 1) → ZMod 7) (j : Fin 8) : Fin 7 :=
  (ZMod.finEquiv 7).symm (rsVal m c j)

/-- The polynomial with coefficient vector `d`. -/
noncomputable def coeffPoly {m : ℕ} (d : Fin (m + 1) → ZMod 7) : (ZMod 7)[X] :=
  ∑ i, C (d i) * X ^ (i : ℕ)

theorem coeff_coeffPoly {m : ℕ} (d : Fin (m + 1) → ZMod 7) (n : ℕ) :
    (coeffPoly d).coeff n = if h : n < m + 1 then d ⟨n, h⟩ else 0 := by
  rw [coeffPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have : n ≠ (b : ℕ) := fun hnb => hb (Fin.ext hnb.symm)
      simp [this]
    · simp
  · apply sum_eq_zero
    intro i _
    have : n ≠ (i : ℕ) := by have := i.2; omega
    simp [this]

theorem eval_coeffPoly {m : ℕ} (d : Fin (m + 1) → ZMod 7) (z : ZMod 7) :
    (coeffPoly d).eval z = ∑ i, d i * z ^ (i : ℕ) := by
  simp [coeffPoly, eval_finsetSum]

theorem natDegree_coeffPoly_le {m : ℕ} (d : Fin (m + 1) → ZMod 7) :
    (coeffPoly d).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_coeffPoly]
  simp [show ¬ N < m + 1 by omega]

theorem coeffPoly_ne_zero {m : ℕ} {d : Fin (m + 1) → ZMod 7} (hd : d ≠ 0) : coeffPoly d ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
  intro h0
  have := coeff_coeffPoly d i
  simp only [h0, coeff_zero, i.2, ↓reduceDIte] at this
  exact hi this.symm

/-- The columns `j < 7` are distinct points of `ZMod 7`. -/
theorem cast_injOn : Set.InjOn (fun j : Fin 8 => ((j : ℕ) : ZMod 7)) {j | j ≠ 7} := by
  intro j hj j' hj' h
  have h1 : (j : ℕ) < 7 := by
    have := j.2
    have : (j : ℕ) ≠ 7 := fun h' => hj (Fin.ext h')
    omega
  have h2 : (j' : ℕ) < 7 := by
    have := j'.2
    have : (j' : ℕ) ≠ 7 := fun h' => hj' (Fin.ext h')
    omega
  have := (ZMod.natCast_eq_natCast_iff' _ _ 7).1 h
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  exact Fin.ext this

/-- Two words of distinct coefficient vectors agree in at most `m` columns. -/
theorem card_agree_rsVal_lt {m : ℕ} {c c' : Fin (m + 1) → ZMod 7} (hcc' : c ≠ c') :
    (univ.filter fun j => rsVal m c j = rsVal m c' j).card < m + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set d := c - c' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hcc'
  have hD0 := coeffPoly_ne_zero hd0
  set Ag := univ.filter fun j => rsVal m c j = rsVal m c' j
  -- the finite columns where the words agree are roots of `coeffPoly d`
  set Z := (Ag.filter fun j => ¬ j = 7).image fun j : Fin 8 => ((j : ℕ) : ZMod 7)
  have hZcard : Z.card = (Ag.filter fun j => ¬ j = 7).card :=
    card_image_of_injOn fun j hj j' hj' h =>
      cast_injOn (mem_filter.1 (mem_coe.1 hj)).2 (mem_filter.1 (mem_coe.1 hj')).2 h
  have hZroots : Z.val ⊆ (coeffPoly d).roots := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_def.2 hz)
    obtain ⟨hjAg, hj7⟩ := mem_filter.1 hj
    have hagree := (mem_filter.1 hjAg).2
    simp only [rsVal, hj7, ↓reduceIte] at hagree
    rw [mem_roots hD0, IsRoot, eval_coeffPoly]
    simp only [hd, Pi.sub_apply, sub_mul, sum_sub_distrib, hagree, sub_self]
  have hZ := card_le_degree_of_subset_roots hZroots
  have hdeg := natDegree_coeffPoly_le d
  have hsplit := card_filter_add_card_filter_not (s := Ag) (fun j => j = 7)
  rw [filter_eq'] at hsplit
  by_cases h7 : (7 : Fin 8) ∈ Ag
  · simp only [h7, ↓reduceIte, card_singleton] at hsplit
    -- agreement at infinity: the coefficient of `X ^ m` vanishes
    have hlast : d (Fin.last m) = 0 := by
      have := (mem_filter.1 h7).2
      simp only [rsVal, ↓reduceIte] at this
      simp [hd, this]
    have hne : (coeffPoly d).natDegree ≠ m := by
      intro hm
      apply hD0
      rw [← leadingCoeff_eq_zero, leadingCoeff, hm, coeff_coeffPoly]
      simpa [Fin.last] using hlast
    omega
  · simp only [h7, ↓reduceIte, card_empty] at hsplit
    omega

theorem card_agree_rsWord_lt {m : ℕ} {c c' : Fin (m + 1) → ZMod 7} (hcc' : c ≠ c') :
    (univ.filter fun j => rsWord m c j = rsWord m c' j).card < m + 1 := by
  have := card_agree_rsVal_lt hcc'
  simpa [rsWord] using this

/-- Distinct coefficient vectors give distinct words (if `m + 1 ≤ 8`). -/
theorem rsWord_injective {m : ℕ} (hm : m + 1 ≤ 8) : Function.Injective (rsWord m) := by
  intro c c' h
  by_contra hne
  have := card_agree_rsWord_lt hne
  simp [h] at this
  omega

/-- **The doubly extended Reed–Solomon code of dimension `m + 1 ≤ 8` over `ZMod 7` is an orthogonal
array of strength `m + 1` and index 1 on 8 columns.** -/
theorem isOA_rsWord {m : ℕ} (hm : m + 1 ≤ 8) :
    IsOA (m + 1) ((univ : Finset (Fin (m + 1) → ZMod 7)).image (rsWord m)) := by
  refine isOA_of_card_of_agree _ ?_ ?_
  · rw [card_image_of_injective _ (rsWord_injective hm), card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  · intro u hu v hv huv
    obtain ⟨c, -, rfl⟩ := mem_image.1 hu
    obtain ⟨c', -, rfl⟩ := mem_image.1 hv
    exact card_agree_rsWord_lt fun h => huv (h ▸ rfl)

/-- `k = 3`, written out: a Laguerre plane of order 7 in index-1 form. -/
theorem rs_three_isOA :
    IsOA 3 ((Finset.univ : Finset (Fin 3 → ZMod 7)).image fun c (j : Fin 8) =>
      (ZMod.finEquiv 7).symm
        (if j = 7 then c 2
          else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2)) := by
  have e : (fun c (j : Fin 8) => (ZMod.finEquiv 7).symm
      (if j = 7 then c 2 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2)) =
      rsWord 2 := by
    funext c j
    simp only [rsWord, rsVal]
    congr 1
    split_ifs
    · rfl
    · simp [Fin.sum_univ_succ]
      ring
  rw [e]
  exact isOA_rsWord (by norm_num)

/-- `k = 4`, written out: an orthogonal array of strength 4 and index 1 with `q + 1 = 8` columns
over 7 symbols. -/
theorem rs_four_isOA :
    IsOA 4 ((Finset.univ : Finset (Fin 4 → ZMod 7)).image fun c (j : Fin 8) =>
      (ZMod.finEquiv 7).symm
        (if j = 7 then c 3 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2 +
          c 3 * ((j : ℕ) : ZMod 7) ^ 3)) := by
  have e : (fun c (j : Fin 8) => (ZMod.finEquiv 7).symm
      (if j = 7 then c 3 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2 +
        c 3 * ((j : ℕ) : ZMod 7) ^ 3)) = rsWord 3 := by
    funext c j
    simp only [rsWord, rsVal]
    congr 1
    split_ifs
    · rfl
    · simp [Fin.sum_univ_succ]
      ring
  rw [e]
  exact isOA_rsWord (by norm_num)

end LaguerreArcs
