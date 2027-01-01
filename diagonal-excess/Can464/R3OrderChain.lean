/-
Proofs of the statements of `R3OrderChallenge.lean` (order `Θ(q^(t−1))` for `k = t + r`),
commissioned by `Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_R3_ORDNUNG.md`.

(L1) lower bound, route of `R3_DIAGONALE.md` (D1), (D2):
1. `cov_comp`: deleting columns (any injective choice of columns) keeps a covering array; used with
   `Fin.castLE` to go from `t + r` to `t + 2` columns.
2. `cov_slice`: the rows with a fixed symbol `a` in column `0`, column `0` deleted, form a covering
   array of strength `t` with `k` columns, from one of strength `t + 1` with `k + 1` columns (D1).
   The slices over the `q` symbols partition the rows (`card_eq_sum_card_slices`).
3. `lower_base`: linear B2 at `t₀ = 2q − 2` (D2), from the proved `Can464.Solution.b2_bound`,
   with `q ⌊x/q⌋ ≤ x`, `r (s − r) ≥ 0` and `qJ − us ≥ 0`; at `u = 2q − 1` the factor `q − 1` cancels.
4. `lower_all`: induction on `t ≥ 2q − 2` over the slices.

(L2) upper bound (`upperBound`): `RangBruecke.exists_coveringArray` gives a finite set of words over
the projective line `ℙ K (K²)`; a bijection `ℙ K (K²) ≃ Fin q` (`RangBruecke.card_lines`) and an
enumeration `Fin N ≃ A` turn it into an array in the sense of `Challenge.lean`.

(L3) explicit upper bound (`upperBoundExplicit`): from the inequality of (L2) by the union bound
`1 − ∑ a j ≤ ∏ (1 − a j)` (`one_sub_sum_le_prod`) and the geometric sum (`explicit_of_rank`).

Covering arrays are handled in the form `Cov` with an arbitrary finite index type (for the slices)
and total assignments `u : Fin k → Fin q`; `cov_iff` shows it is the definition of
`Challenge.lean` for `ι = Fin N` and `q > 0`.
-/
module

public import Mathlib
public import Can464.R3OrderChallenge
public import Can464.Solution
public import Can464.RangBruecke

@[expose] public section

namespace Can464.R3Order

open Finset

universe u

/-- The covering-array predicate of the statement file is the one of `Challenge.lean`. -/
theorem isCoveringArray_iff (N t k q : ℕ) (A : Fin N → Fin k → Fin q) :
    IsCoveringArray N t k q A ↔ Can464.IsCoveringArray N t k q A :=
  Iff.rfl

/-- Covering array of strength `t` with rows indexed by an arbitrary type `ι`, stated with total
assignments `u : Fin k → Fin q` (only the values on `T` matter). -/
def Cov {ι : Type} (t k q : ℕ) (A : ι → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t → ∀ u : Fin k → Fin q, ∃ i, ∀ c ∈ T, A i c = u c

theorem cov_of_isCoveringArray {N t k q : ℕ} {A : Fin N → Fin k → Fin q}
    (h : IsCoveringArray N t k q A) : Cov t k q A := by
  intro T hT u
  obtain ⟨i, hi⟩ := h T hT (fun c => u c)
  exact ⟨i, fun c hc => hi ⟨c, hc⟩⟩

theorem isCoveringArray_of_cov {N t k q : ℕ} (hq : 0 < q) {A : Fin N → Fin k → Fin q}
    (h : Cov t k q A) : IsCoveringArray N t k q A := by
  classical
  intro T hT u
  obtain ⟨i, hi⟩ := h T hT (fun c => if hc : c ∈ T then u ⟨c, hc⟩ else ⟨0, hq⟩)
  exact ⟨i, fun c => by simpa [c.2] using hi c c.2⟩

/-- For `q > 0` the two forms agree. -/
theorem cov_iff {N t k q : ℕ} (hq : 0 < q) (A : Fin N → Fin k → Fin q) :
    Cov t k q A ↔ IsCoveringArray N t k q A :=
  ⟨isCoveringArray_of_cov hq, cov_of_isCoveringArray⟩

/-- Reindexing the rows along an equivalence. -/
theorem cov_reindex {ι κ : Type} (e : κ ≃ ι) {t k q : ℕ} {A : ι → Fin k → Fin q}
    (h : Cov t k q A) : Cov t k q (fun j => A (e j)) := by
  intro T hT u
  obtain ⟨i, hi⟩ := h T hT u
  exact ⟨e.symm i, by simpa using hi⟩

/-- **Step 1, deleting columns.** Keeping the columns `f c` for an injective `f` keeps a covering
array of the same strength. -/
theorem cov_comp {ι : Type} {t k k' q : ℕ} (hq : 0 < q) {A : ι → Fin k → Fin q}
    (f : Fin k' → Fin k) (hf : Function.Injective f) (h : Cov t k q A) :
    Cov t k' q (fun i c => A i (f c)) := by
  classical
  intro T hT u
  let u' : Fin k → Fin q := fun c => if hc : ∃ d, f d = c then u hc.choose else ⟨0, hq⟩
  obtain ⟨i, hi⟩ := h (T.map ⟨f, hf⟩) (by rw [card_map, hT]) u'
  refine ⟨i, fun d hd => ?_⟩
  have hex : ∃ d', f d' = f d := ⟨d, rfl⟩
  have hspec : hex.choose = d := hf hex.choose_spec
  show A i (f d) = u d
  rw [hi (f d) (mem_map_of_mem _ hd)]
  simp only [u', hex, ↓reduceDIte, hspec]

/-- **Step 2, symbol cut (D1).** The rows with symbol `a` in column `0`, with column `0` deleted,
form a covering array of strength `t` with `k` columns. -/
theorem cov_slice {ι : Type} {t k q : ℕ} {A : ι → Fin (k + 1) → Fin q}
    (h : Cov (t + 1) (k + 1) q A) (a : Fin q) :
    Cov t k q (fun (i : {i // A i 0 = a}) c => A i.1 c.succ) := by
  classical
  intro T hT u
  have hcard : (insert 0 (T.map (Fin.succEmb k))).card = t + 1 := by
    rw [card_insert_of_notMem, card_map, hT]
    simp [Fin.succ_ne_zero]
  obtain ⟨i, hi⟩ := h _ hcard (Fin.cons a u)
  refine ⟨⟨i, ?_⟩, fun c hc => ?_⟩
  · simpa using hi 0 (mem_insert_self _ _)
  · simpa using hi c.succ (mem_insert_of_mem (mem_map_of_mem _ hc))

/-- The slices by the symbol in column `0` partition the rows. -/
theorem card_eq_sum_card_slices {ι : Type} [Fintype ι] {k q : ℕ} (A : ι → Fin (k + 1) → Fin q) :
    Fintype.card ι = ∑ a : Fin q, Fintype.card {i // A i 0 = a} := by
  classical
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun i => A i 0) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.card_subtype]

/-- `C(2q − 1, 2) = (2q − 1)(q − 1)`. -/
theorem choose_two_base (q : ℕ) (hq : 2 ≤ q) :
    ((((2 * q - 2) + 1).choose 2 : ℕ) : ℤ) = (2 * (q : ℤ) - 1) * ((q : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have h1 : 2 * (m + 2) - 2 + 1 = 2 * m + 3 := by omega
  have h2 : (2 * m + 3) * (2 * m + 3 - 1) = 2 * ((2 * m + 3) * (m + 1)) := by
    rw [show 2 * m + 3 - 1 = 2 * (m + 1) by omega]; ring
  rw [h1, Nat.choose_two_right, h2, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast
  ring

/-- **Step 3, linear B2 at `t₀ = 2q − 2` (D2).** Every `CA(N; 2q − 2, 2q, q)` satisfies
`q^t₀ (q − 1) ≤ (2q² − q + 1)(N − q^t₀)`. -/
theorem lower_base (q N : ℕ) (hq : 2 ≤ q) (A : Fin N → Fin (2 * q - 2 + 2) → Fin q)
    (hA : Can464.IsCoveringArray N (2 * q - 2) (2 * q - 2 + 2) q A) :
    (q : ℤ) ^ (2 * q - 2) * ((q : ℤ) - 1)
      ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ (2 * q - 2)) := by
  obtain ⟨-, hB⟩ := Can464.Solution.b2_bound (2 * q - 2) q N hq (by omega) A hA
  simp only [Can464.dB2, Can464.lhsB2] at hB
  rw [choose_two_base q hq] at hB
  have ht : ((2 * q - 2 : ℕ) : ℤ) = 2 * (q : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ht] at hB
  set P : ℤ := (q : ℤ) ^ (2 * q - 2) with hP
  set x : ℤ := (N : ℤ) - P with hx
  set Q : ℤ := (q : ℤ) with hQ
  have hQ2 : (2 : ℤ) ≤ Q := by rw [hQ]; exact_mod_cast hq
  set s : ℤ := Q - 1 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set y : ℤ := x / Q with hy
  set r : ℤ := y % s with hr
  -- `q ⌊x/q⌋ ≤ x`, `0 ≤ r < s`
  have hyx : Q * y ≤ x := Int.mul_ediv_self_le (by linarith)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by linarith)
  have hrs : r < s := Int.emod_lt_of_pos _ hs0
  -- `q J − u s = (2q − 1)(q − 1)² ≥ 0`, `J r (s − r) ≥ 0`
  have hcoef : Q * ((2 * Q - 1) * s) - (2 * Q - 2 + 1) * s = (2 * Q - 1) * s * s := by
    rw [hs]; ring
  have hcoef0 : 0 ≤ (2 * Q - 1) * s * s := by
    have : 0 ≤ 2 * Q - 1 := by linarith
    positivity
  have hrem : 0 ≤ (2 * Q - 1) * s * r * (s - r) := by
    have : 0 ≤ 2 * Q - 1 := by linarith
    have : 0 ≤ s - r := by linarith
    positivity
  have h1 : (2 * Q - 1) * s * s * (Q * y) ≤ (2 * Q - 1) * s * s * x :=
    mul_le_mul_of_nonneg_left hyx hcoef0
  rw [hcoef] at hB
  -- `D = P s (u − q) = P s s` and `q · lhs ≤ s (2q² − q + 1) x`
  have key : s * (P * s) ≤ s * ((2 * Q ^ 2 - Q + 1) * x) := by
    have hD : P * s * (2 * Q - 2 + 1 - Q) = s * (P * s) := by rw [hs]; ring
    rw [hD] at hB
    nlinarith
  have := le_of_mul_le_mul_left key hs0
  rw [hs] at this
  exact this

/-- **Step 4, induction over the slices (D1).** For `t ≥ 2q − 2` every covering array of strength
`t` with `t + 2` columns, rows indexed by a finite type `ι`, satisfies the bound of (L1). -/
theorem lower_all (q : ℕ) (hq : 2 ≤ q) :
    ∀ t, 2 * q - 2 ≤ t → ∀ (ι : Type) [Fintype ι] (A : ι → Fin (t + 2) → Fin q),
      Cov t (t + 2) q A →
        (q : ℤ) ^ t * ((q : ℤ) - 1)
          ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((Fintype.card ι : ℤ) - (q : ℤ) ^ t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro ι _ A hA
    let e := Fintype.equivFin ι
    have hA' := cov_reindex e.symm hA
    exact lower_base q (Fintype.card ι) hq _ (isCoveringArray_of_cov (by omega) hA')
  | succ t ht ih =>
    intro ι _ A hA
    classical
    have hs : ∀ a : Fin q,
        (q : ℤ) ^ t * ((q : ℤ) - 1)
          ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((Fintype.card {i // A i 0 = a} : ℤ) - (q : ℤ) ^ t) :=
      fun a => ih {i // A i 0 = a} _ (cov_slice (k := t + 2) hA a)
    have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin q))) => hs a
    rw [card_eq_sum_card_slices (k := t + 2) A]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
      at hsum
    push_cast
    rw [pow_succ]
    nlinarith [hsum]

/-- **(L1)** proved. -/
theorem lowerBound : LowerBound := by
  intro q r t N hq hr ht A hA
  have hcov : Cov t (t + 2) q (fun i c => A i (Fin.castLE (by omega) c)) :=
    cov_comp (by omega) _ (Fin.castLE_injective _) (cov_of_isCoveringArray hA)
  simpa using lower_all q hq t ht (Fin N) _ hcov

/-! ### (L2) upper bound: transfer of `RangBruecke.exists_coveringArray` -/

open Projectivization in
open scoped LinearAlgebra.Projectivization in
/-- **(L2)** proved. The rank-loss covering array of `RangBruecke.exists_coveringArray` (a finite
set of words over the projective line `ℙ K (K²)`) is written as an array `Fin N → Fin (t + r) → Fin q`
in the sense of `Challenge.lean`: the rows are enumerated by `Finset.equivFin`, the `q = s + 1`
points of the line (`RangBruecke.card_lines`) by a bijection `ℙ K (K²) ≃ Fin q`. `N` is the number
of words of the set; the inequality is the one of `exists_coveringArray` after `s = |K|`,
`q = s + 1`. -/
theorem upperBound : UpperBound.{u} := by
  intro K _ _ s q t r hs hq hr
  classical
  obtain ⟨A, hA, hcard⟩ := Can464.RangBruecke.exists_coveringArray (K := K) t r hr
  let _ : Fintype (ℙ K (Fin 2 → K)) := Fintype.ofFinite _
  have hQ : Fintype.card (ℙ K (Fin 2 → K)) = q := by
    rw [← Nat.card_eq_fintype_card, Can464.RangBruecke.card_lines, hs, hq]
  let e : ℙ K (Fin 2 → K) ≃ Fin q := Fintype.equivFinOfCardEq hQ
  let g : Fin A.card ≃ A := A.equivFin.symm
  refine ⟨A.card, fun j c => e ((g j).1 c), ?_, ?_⟩
  · intro T hT u
    obtain ⟨a, ha, hau⟩ := hA T hT (fun c => e.symm (u c))
    refine ⟨g.symm ⟨a, ha⟩, fun c => ?_⟩
    simp [hau c]
  · subst hs hq
    exact hcard

/-! ### (L3) upper bound, explicit rational form -/

/-- Union bound (Weierstrass product inequality): for `0 ≤ a i ≤ 1`,
`1 − ∑ a i ≤ ∏ (1 − a i)`. -/
theorem one_sub_sum_le_prod {ι : Type} (S : Finset ι) (a : ι → ℚ)
    (h0 : ∀ i ∈ S, 0 ≤ a i) (h1 : ∀ i ∈ S, a i ≤ 1) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have ih' := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    have hai0 := h0 i (mem_insert_self _ _)
    have hai1 := h1 i (mem_insert_self _ _)
    have hsum : 0 ≤ ∑ j ∈ S, a j := sum_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℚ) ≤ 1 - a i)]

/-- From the inequality of (L2) to the explicit form of (L3): if `s ≥ 2`, `q = s + 1`, `r ≥ 1`,
`n = t + r`, `D = t + 2r − 1` and `N · s^(D n) + q^n ∏_{j<n} (s^D − s^j) ≤ q^n s^(D n)` in `ℕ`, then
`N − q^t ≤ q^t ((1 + 1/s)^r · s/(s − 1) − 1)` in `ℚ`. Route: `1 − ∏ (1 − s^(j−D)) ≤ ∑ s^(j−D)`
(union bound) and `∑_{j<n} s^j ≤ s^n/(s − 1)` (geometric sum). -/
theorem explicit_of_rank (s t r N : ℕ) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (h : N * s ^ ((t + 2 * r - 1) * (t + r))
          + (s + 1) ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))
        ≤ (s + 1) ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r))) :
    (N : ℚ) - ((s + 1 : ℕ) : ℚ) ^ t ≤
      ((s + 1 : ℕ) : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1) := by
  set D := t + 2 * r - 1 with hD
  set n := t + r with hn
  have hnD : n ≤ D := by omega
  set x : ℚ := (s : ℚ) with hx
  have hx2 : (2 : ℚ) ≤ x := by rw [hx]; exact_mod_cast hs
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxD : 0 < x ^ D := pow_pos hx0 D
  let a : Fin n → ℚ := fun j => x ^ (j : ℕ) / x ^ D
  have ha0 : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ a j := fun j _ => by positivity
  have ha1 : ∀ j ∈ (univ : Finset (Fin n)), a j ≤ 1 := fun j _ => by
    rw [div_le_one hxD]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  -- the product in `ℚ`
  have hprod : ((∏ j : Fin n, (s ^ D - s ^ (j : ℕ)) : ℕ) : ℚ)
      = x ^ (D * n) * ∏ j : Fin n, (1 - a j) := by
    rw [Nat.cast_prod]
    have hpow : x ^ (D * n) = ∏ _j : Fin n, x ^ D := by
      rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
    rw [hpow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]
    push_cast
    rw [← hx]
    simp only [a]
    field_simp
  -- the inequality of (L2) in `ℚ`, divided by `s^(D n)`
  have hq : ((N : ℚ) + ((s + 1 : ℕ) : ℚ) ^ n * ∏ j : Fin n, (1 - a j)) * x ^ (D * n)
      ≤ ((s + 1 : ℕ) : ℚ) ^ n * x ^ (D * n) := by
    have hc : ((N * s ^ (D * n) + (s + 1) ^ n * ∏ j : Fin n, (s ^ D - s ^ (j : ℕ)) : ℕ) : ℚ)
        ≤ (((s + 1) ^ n * s ^ (D * n) : ℕ) : ℚ) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hprod] at hc
    push_cast at hc ⊢
    linarith
  have hq' : (N : ℚ) + ((s + 1 : ℕ) : ℚ) ^ n * ∏ j : Fin n, (1 - a j)
      ≤ ((s + 1 : ℕ) : ℚ) ^ n := le_of_mul_le_mul_right hq (pow_pos hx0 _)
  -- union bound and geometric sum
  have hunion := one_sub_sum_le_prod univ a ha0 ha1
  have hgeom : (∑ j : Fin n, x ^ (j : ℕ)) * (x - 1) = x ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j), geom_sum_mul]
  have hsuma : ∑ j : Fin n, a j = (∑ j : Fin n, x ^ (j : ℕ)) / x ^ D := by
    simp only [a, sum_div]
  have hsum_le : (∑ j : Fin n, x ^ (j : ℕ)) ≤ x ^ n / (x - 1) := by
    rw [le_div_iff₀ hx1, hgeom]; linarith
  have hQn : (0 : ℚ) ≤ ((s + 1 : ℕ) : ℚ) ^ n := by positivity
  -- `N ≤ q^n ∑ a j ≤ q^n s^n / ((s − 1) s^D)`
  have hN : (N : ℚ) ≤ ((s + 1 : ℕ) : ℚ) ^ n * (x ^ n / (x - 1) / x ^ D) := by
    have h1 : (N : ℚ) ≤ ((s + 1 : ℕ) : ℚ) ^ n * ∑ j : Fin n, a j := by nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hQn)
    rw [hsuma]
    exact div_le_div_of_nonneg_right hsum_le hxD.le
  -- the right-hand side of (L3) is `q^n s^n / ((s − 1) s^D)`
  have hrhs : ((s + 1 : ℕ) : ℚ) ^ t * ((1 + 1 / x) ^ r * (x / (x - 1)) - 1)
      = ((s + 1 : ℕ) : ℚ) ^ n * (x ^ n / (x - 1) / x ^ D) - ((s + 1 : ℕ) : ℚ) ^ t := by
    have hDr : D + 1 = n + r := by omega
    have hpow : x ^ n * x ^ r = x * x ^ D := by
      rw [← pow_add, ← pow_succ', hDr]
    have h1x : 1 + 1 / x = (x + 1) / x := by field_simp
    have hcast : ((s + 1 : ℕ) : ℚ) = x + 1 := by rw [hx]; push_cast; ring
    rw [h1x, div_pow, hcast, hn, pow_add, ← hn]
    have : x - 1 ≠ 0 := hx1.ne'
    have : x ^ r ≠ 0 := (pow_pos hx0 r).ne'
    have hfrac : x ^ n / ((x - 1) * x ^ D) = x / (x ^ r * (x - 1)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (x - 1) * hpow
    rw [div_div, hfrac]
    field_simp
  rw [hrhs]
  linarith

open Projectivization in
open scoped LinearAlgebra.Projectivization in
/-- **(L3)** proved: the array of (L2) satisfies the explicit bound. -/
theorem upperBoundExplicit : UpperBoundExplicit.{u} := by
  intro K _ _ s q t r hs hq hr
  obtain ⟨N, A, hA, hN⟩ := upperBound.{u} K s q t r hs hq hr
  refine ⟨N, A, hA, ?_⟩
  have hs2 : 2 ≤ s := hs ▸ Fintype.one_lt_card
  subst hq
  exact explicit_of_rank s t r N hs2 hr hN

end Can464.R3Order
