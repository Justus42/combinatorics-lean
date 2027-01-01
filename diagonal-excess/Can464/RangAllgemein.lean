/-
Claim RA1 of `Justus42/covering-arrays-theory`, `docs/fernziel/R3_RANG_ALLGEMEIN.md`, §1
(universal covering by the rank-loss set; Beleg B there).

Setting of the source: `K` a finite field, `t r : ℕ`, `r ≥ 1`, `n = t + r`, `D = t + 2r − 1`.
Symbols are the lines of `K²`, given by nonzero representatives. For arbitrary linear maps
`T i : K² → K^D` the set of words whose image vectors `T i (u i)` are linearly dependent meets
every `t`-fixing: whatever `t` coordinates `F` and nonzero representatives on `F` are fixed, the
free coordinates can be completed by nonzero vectors so that the family becomes dependent.

What is formalised here:
* `linearIndependent_smul_iff`, `linearIndependent_rep_iff`: linear independence does not change
  when single vectors (or single representatives) are scaled by nonzero scalars. So the rank-loss
  set depends only on the lines, not on the chosen representatives.
* `ra1`: RA1 in representative form, for every field `K` (finiteness of `K` is not used, so the
  statement is stated without it; it contains the finite case).
* `ra1_fails_for_dim_t_add_two_r`: control, the smallest case of RA1-max (`t = 0`, `r = 1`): with
  `D = t + 2r` the conclusion fails.
* `card_linearIndependent_eval`, `ra2_general`, `ra2`: RA2 of the source (§2), the averaging
  bound, for a finite field `K`, stated without division:
  `|A| · s^(D n) + |Q|^n · ∏_{j<n} (s^D − s^j) ≤ |Q|^n · s^(D n)` for some choice of the `T i`.
  `Q` is any finite set of symbols with nonzero representatives `rep`; the lines of `K²` with
  chosen representatives are a special case (that `|Q| = s + 1` for the lines is not formalised).
  The count of linearly independent families is Mathlib's `card_linearIndependent`.

Proof route (deviates in form from the source, same dimension count): the source splits into
case I (fixed vectors dependent), case IIa (some reduced map not injective) and case IIb (the sum
map on `(K²)^r` into the quotient of dimension `2r − 1` has a kernel). Here the three cases are
handled at once by one kernel argument without a quotient: the linear map
`(a, x) ↦ ∑_{i ∈ F} a i • T i (u i) + ∑_{i ∉ F} T i (x i)` goes from a space of dimension
`t + 2r` to `K^D` of dimension `t + 2r − 1`, so it has a nonzero kernel vector `(a, x)`.
Free coordinates with `x i ≠ 0` take `x i`, free coordinates with `x i = 0` take an arbitrary
nonzero vector (coefficient `0`), fixed coordinates keep `u i` (coefficient `a i`). If `x = 0`
then `a ≠ 0` (this is case I of the source); otherwise some free coefficient is `1`.
-/
module

public import Mathlib

@[expose] public section

namespace Can464.RangAllgemein

open Module

variable {K : Type*} [Field K]

/-- Linear independence is unchanged when every vector is scaled by a nonzero scalar. -/
theorem linearIndependent_smul_iff {ι V : Type*} [AddCommGroup V] [Module K V]
    (v : ι → V) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    LinearIndependent K (fun i => c i • v i) ↔ LinearIndependent K v := by
  have h := LinearIndependent.units_smul_iff v (fun i => Units.mk0 (c i) (hc i))
  have he : ((fun i => Units.mk0 (c i) (hc i)) • v) = fun i => c i • v i := by
    funext i
    simp [Units.smul_def]
  rwa [he] at h

/-- Independence of the representatives: if `w i = c i • u i` with all `c i ≠ 0`, then the image
families `T i (w i)` and `T i (u i)` are linearly independent together or not at all. -/
theorem linearIndependent_rep_iff {ι V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (T : ι → V →ₗ[K] W) (u w : ι → V) (c : ι → K)
    (hc : ∀ i, c i ≠ 0) (hw : ∀ i, w i = c i • u i) :
    LinearIndependent K (fun i => T i (w i)) ↔ LinearIndependent K (fun i => T i (u i)) := by
  have he : (fun i => T i (w i)) = fun i => c i • T i (u i) := by
    funext i
    rw [hw i, map_smul]
  rw [he]
  exact linearIndependent_smul_iff _ c hc

/-- **RA1** (representative form). Let `r ≥ 1`, `D = t + 2r − 1` and let
`T i : K² → K^D` (`i < t + r`) be arbitrary linear maps. For every set `F` of `t` coordinates and
every choice `u` with `u i ≠ 0` on `F`, there is `u'` with `u' i ≠ 0` for all `i`, `u' i = u i`
on `F`, and the family `T i (u' i)` linearly dependent. -/
theorem ra1 (t r : ℕ) (hr : 1 ≤ r)
    (T : Fin (t + r) → (Fin 2 → K) →ₗ[K] (Fin (t + 2 * r - 1) → K))
    (F : Finset (Fin (t + r))) (hF : F.card = t)
    (u : Fin (t + r) → Fin 2 → K) (hu : ∀ i ∈ F, u i ≠ 0) :
    ∃ u' : Fin (t + r) → Fin 2 → K, (∀ i, u' i ≠ 0) ∧ (∀ i ∈ F, u' i = u i) ∧
      ¬ LinearIndependent K (fun i => T i (u' i)) := by
  classical
  -- The map `(a, x) ↦ ∑_{j ∈ F} a j • T j (u j) + ∑_{j ∉ F} T j (x j)`.
  let L : ((F → K) × (↥(Fᶜ) → (Fin 2 → K))) →ₗ[K] (Fin (t + 2 * r - 1) → K) :=
    (∑ j : F, (LinearMap.proj (R := K) (φ := fun _ : F => K) j).smulRight (T j (u j)))
        ∘ₗ LinearMap.fst K _ _
      + (∑ j : ↥(Fᶜ), T j ∘ₗ LinearMap.proj (R := K) (φ := fun _ : ↥(Fᶜ) => Fin 2 → K) j)
        ∘ₗ LinearMap.snd K _ _
  have hL : ∀ a x, L (a, x) = ∑ j : F, a j • T j (u j) + ∑ j : ↥(Fᶜ), T j (x j) := by
    intro a x
    simp [L]
  -- Dimension count: `t + 2r − 1 < t + 2r`.
  have hdim : finrank K (Fin (t + 2 * r - 1) → K) < finrank K ((F → K) × (↥(Fᶜ) → (Fin 2 → K))) := by
    simp only [Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi_fintype, Fintype.card_coe, Finset.card_compl, hF, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨⟨a, x⟩, hker, hne⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  rw [LinearMap.mem_ker, hL] at hker
  -- Extend `x` to all coordinates (zero on `F`).
  let x' : Fin (t + r) → Fin 2 → K := fun i => if h : i ∈ Fᶜ then x ⟨i, h⟩ else 0
  let a' : Fin (t + r) → K := fun i => if h : i ∈ F then a ⟨i, h⟩ else 0
  let e : Fin 2 → K := Pi.single 0 1
  have he : e ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e] at this
  let u' : Fin (t + r) → Fin 2 → K := fun i => if i ∈ F then u i else if x' i = 0 then e else x' i
  let c : Fin (t + r) → K := fun i => if i ∈ F then a' i else if x' i = 0 then 0 else 1
  refine ⟨u', ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ F
    · simp only [u', hi, ↓reduceIte]
      exact hu i hi
    · by_cases hx : x' i = 0
      · simp only [u', hi, hx, ↓reduceIte]
        exact he
      · simp only [u', hi, hx]
        exact hx
  · intro i hi
    simp [u', hi]
  · -- The relation `∑ c i • T i (u' i) = 0` with `c ≠ 0`.
    have h1 : ∑ i ∈ F, c i • T i (u' i) = ∑ j : F, a j • T j (u j) := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [c, u', a', j.2]
    have h2 : ∑ i ∈ Fᶜ, c i • T i (u' i) = ∑ j : ↥(Fᶜ), T j (x j) := by
      rw [← Finset.sum_coe_sort Fᶜ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj : (j : Fin (t + r)) ∉ F := Finset.mem_compl.mp j.2
      have hxj : x' j = x j := dite_eq_left j.2
      by_cases hx : x j = 0
      · simp [c, u', hj, hxj, hx]
      · simp [c, u', hj, hxj, hx]
    have hsum : ∑ i, c i • T i (u' i) = 0 := by
      rw [← Finset.sum_add_sum_compl F, h1, h2, hker]
    have hc0 : ∃ i, c i ≠ 0 := by
      by_cases hx : x = 0
      · have ha : a ≠ 0 := by
          intro ha
          exact hne (by rw [ha, hx]; rfl)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
        refine ⟨j, ?_⟩
        simpa [c, a', j.2] using hj
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
        have hjF : (j : Fin (t + r)) ∉ F := Finset.mem_compl.mp j.2
        have hxj : x' j = x j := dite_eq_left j.2
        have hj' : x j ≠ 0 := hj
        refine ⟨j, ?_⟩
        simp [c, hjF, hxj, hj']
    intro hli
    obtain ⟨i, hi⟩ := hc0
    exact hi (Fintype.linearIndependent_iff.mp hli c hsum i)

/-- Control for the dimension bound (RA1-max of the source, smallest case `t = 0`, `r = 1`):
with target dimension `t + 2r = 2` instead of `t + 2r − 1 = 1` the conclusion of `ra1` fails for
`T 0 = id`, because a single nonzero vector is linearly independent. So `ra1` really uses
`D = t + 2r − 1`. -/
theorem ra1_fails_for_dim_t_add_two_r :
    ¬ ∀ T : Fin (0 + 1) → (Fin 2 → K) →ₗ[K] (Fin (0 + 2 * 1) → K),
      ∃ u' : Fin (0 + 1) → Fin 2 → K, (∀ i, u' i ≠ 0) ∧
        ¬ LinearIndependent K (fun i => T i (u' i)) := by
  intro h
  obtain ⟨u', hu', hli⟩ := h (fun _ => LinearMap.id)
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact hli (linearIndependent_unique_iff.mpr (by rw [LinearMap.id_apply]; exact hu' _))

/-! ### RA2: the averaging bound -/

section RA2

open Finset

variable [Fintype K]

omit [Fintype K] in
/-- Evaluation at a nonzero vector of `K²` is onto: some linear map sends `v` to `y`. -/
theorem exists_linearMap_apply_eq {W : Type*} [AddCommGroup W] [Module K W]
    {v : Fin 2 → K} (hv : v ≠ 0) (y : W) : ∃ T : (Fin 2 → K) →ₗ[K] W, T v = y := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
  exact ⟨f.smulRight y, by simp [hf]⟩

/-- For one word: if all `v i ≠ 0` and `n ≤ D`, the number of tuples of linear maps
`T i : K² → K^D` with `(T i (v i))_i` linearly independent is `s^(D n) · ∏_{j<n} (s^D − s^j)`,
`s = |K|`. Uses Mathlib's `card_linearIndependent` for the count of independent families. -/
theorem card_linearIndependent_eval (n D : ℕ) (hnD : n ≤ D) (v : Fin n → Fin 2 → K)
    (hv : ∀ i, v i ≠ 0) :
    Nat.card {T : Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K) //
        LinearIndependent K (fun i => T i (v i))}
      = Fintype.card K ^ (D * n) *
          ∏ j : Fin n, (Fintype.card K ^ D - Fintype.card K ^ (j : ℕ)) := by
  classical
  have : Finite (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) := Module.finite_of_finite K
  let _ : Fintype (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) := Fintype.ofFinite _
  -- `Φ T = (T i (v i))_i`, additive and onto
  let Φ : (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) →+ (Fin n → Fin D → K) :=
    AddMonoidHom.mk' (fun T i => T i (v i)) (fun T T' => by funext i; simp)
  have hΦ : Function.Surjective Φ := by
    intro y
    choose T hT using fun i => exists_linearMap_apply_eq (hv i) (y i)
    exact ⟨T, funext hT⟩
  -- all fibres have the size `c` of the kernel
  set c := #{T | Φ T = 0} with hc
  have hfib : ∀ y, #{T | Φ T = y} = c := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range Φ (hΦ y) (hΦ 0)
  have hcardM : Fintype.card (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K))
      = Fintype.card K ^ (D * n) * Fintype.card K ^ (D * n) := by
    rw [Module.card_eq_pow_finrank (K := K), Module.finrank_pi_fintype]
    simp only [Module.finrank_linearMap, Module.finrank_fin_fun, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_add]
    congr 1
    ring
  have hcardY : Fintype.card (Fin n → Fin D → K) = Fintype.card K ^ (D * n) := by
    simp [← pow_mul, mul_comm]
  have hcM : Fintype.card (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K))
      = Fintype.card (Fin n → Fin D → K) * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcval : c = Fintype.card K ^ (D * n) := by
    rw [hcardM, hcardY] at hcM
    have hpos : 0 < Fintype.card K ^ (D * n) := pow_pos Fintype.card_pos _
    exact (Nat.eq_of_mul_eq_mul_left hpos hcM).symm
  -- count the independent ones fibre by fibre
  have hLI : #{T | LinearIndependent K (Φ T)}
      = #{w : Fin n → Fin D → K | LinearIndependent K w} * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Φ)
      (t := univ.filter fun w : Fin n → Fin D → K => LinearIndependent K w)
      (fun T hT => by simpa using hT)]
    rw [Finset.sum_const_nat (m := c)]
    intro y hy
    rw [← hfib y]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hT
    rw [hT]
    simpa using hy
  have hcount := card_linearIndependent (K := K) (V := Fin D → K) (k := n)
    (by rw [Module.finrank_fin_fun]; exact hnD)
  rw [Module.finrank_fin_fun, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hΦT : ∀ T, Φ T = fun i => T i (v i) := fun _ => rfl
  rw [Finset.filter_congr (q := fun T => LinearIndependent K (Φ T))
    (fun T _ => by rw [hΦT]), hLI, hcount, hcval, mul_comm]

/-- **RA2** (general form, `n ≤ D`). For every family of nonzero representatives
`rep : Q → K²` there are linear maps `T i : K² → K^D` such that the rank-loss set
`A = {a : Q^n | (T i (rep (a i)))_i linearly dependent}` satisfies
`|A| · s^(D n) + |Q|^n · ∏_{j<n} (s^D − s^j) ≤ |Q|^n · s^(D n)`,
i.e. `|A| ≤ |Q|^n · (1 − ∏_{j<n} (1 − s^(j−D)))` (`s = |K|`); since `|A|` is an integer, also
the floor. Proof: average of `|A|` over all tuples `T`. -/
theorem ra2_general (n D : ℕ) (hnD : n ≤ D) {Q : Type*} [Fintype Q] (rep : Q → Fin 2 → K)
    (hrep : ∀ a, rep a ≠ 0) :
    ∃ T : Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K),
      Nat.card {a : Fin n → Q // ¬ LinearIndependent K (fun i => T i (rep (a i)))}
          * Fintype.card K ^ (D * n)
        + Fintype.card Q ^ n * ∏ j : Fin n, (Fintype.card K ^ D - Fintype.card K ^ (j : ℕ))
      ≤ Fintype.card Q ^ n * Fintype.card K ^ (D * n) := by
  classical
  have : Finite (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) := Module.finite_of_finite K
  let _ : Fintype (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) := Fintype.ofFinite _
  set S := Fintype.card K ^ (D * n) with hS
  set P := ∏ j : Fin n, (Fintype.card K ^ D - Fintype.card K ^ (j : ℕ)) with hP
  set N := Fintype.card (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) with hN
  let bad : (Fin n → (Fin 2 → K) →ₗ[K] (Fin D → K)) → (Fin n → Q) → Prop :=
    fun T a => ¬ LinearIndependent K (fun i => T i (rep (a i)))
  -- per word: `#{T | bad T a} + S * P = N`
  have hword : ∀ a : Fin n → Q, #{T | bad T a} + S * P = N := by
    intro a
    have h := card_linearIndependent_eval n D hnD (fun i => rep (a i)) (fun i => hrep (a i))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [← h, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  -- `N = S * S`
  have hNS : N = S * S := by
    have h := card_linearIndependent_eval n D hnD (fun _ => (Pi.single 0 1 : Fin 2 → K))
      (fun _ h => by simpa using congrFun h 0)
    have hcardM : N = Fintype.card K ^ (D * n) * Fintype.card K ^ (D * n) := by
      rw [hN, Module.card_eq_pow_finrank (K := K), Module.finrank_pi_fintype]
      simp only [Module.finrank_linearMap, Module.finrank_fin_fun, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_add]
      congr 1
      ring
    exact hcardM
  -- double counting
  have hswap : ∑ T, #{a | bad T a} = ∑ a, #{T | bad T a} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : ∑ a : Fin n → Q, #{T | bad T a} + Fintype.card Q ^ n * (S * P)
      = Fintype.card Q ^ n * N := by
    have := Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (Fin n → Q))) => hword a)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at this
    exact this
  -- some `T` is at most average
  obtain ⟨T, -, hT⟩ := Finset.exists_le_of_sum_le (s := univ)
    (f := fun T => #{a | bad T a} * N) (g := fun _ => ∑ T', #{a | bad T' a})
    Finset.univ_nonempty (by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hN, mul_comm])
  refine ⟨T, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change #{a | bad T a} * S + Fintype.card Q ^ n * P ≤ Fintype.card Q ^ n * S
  rw [hswap, hNS] at hT
  rw [hNS] at htot
  have hSpos : 0 < S := pow_pos Fintype.card_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hSpos
  nlinarith [hT, htot]

/-- **RA2** in the setting of the source: `n = t + r`, `D = t + 2r − 1`, `r ≥ 1`. With `Q` the
`q = s + 1` lines of `K²` and `rep` a choice of nonzero representatives this is
`|A| ≤ ⌊q^(t+r) · (1 − ∏_{h=r}^{t+2r−1} (1 − s^(−h)))⌋` (substitute `h = D − j`). -/
theorem ra2 (t r : ℕ) (hr : 1 ≤ r) {Q : Type*} [Fintype Q] (rep : Q → Fin 2 → K)
    (hrep : ∀ a, rep a ≠ 0) :
    ∃ T : Fin (t + r) → (Fin 2 → K) →ₗ[K] (Fin (t + 2 * r - 1) → K),
      Nat.card {a : Fin (t + r) → Q // ¬ LinearIndependent K (fun i => T i (rep (a i)))}
          * Fintype.card K ^ ((t + 2 * r - 1) * (t + r))
        + Fintype.card Q ^ (t + r) *
            ∏ j : Fin (t + r), (Fintype.card K ^ (t + 2 * r - 1) - Fintype.card K ^ (j : ℕ))
      ≤ Fintype.card Q ^ (t + r) * Fintype.card K ^ ((t + 2 * r - 1) * (t + r)) :=
  ra2_general (t + r) (t + 2 * r - 1) (by omega) rep hrep

end RA2

end Can464.RangAllgemein
