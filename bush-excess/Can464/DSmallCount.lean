/-
Glieder L8–L11 and the main statements `SatzD`, `SatzDFree` of `DSmallChallenge.lean` (building
plan `versuche/lean-satz-d-bauplan.md`; source `docs/manuskript/r1_manuskript.tex`, proof of
Theorem D, second paragraph).

Route: let `E` be `q²` rows forming an index-one orthogonal array on the columns `i.succ`
(`DSmallCut.lean`). The rows of `E` and the axes are the lines of a projective plane of order `q`
on `Pt q` (`planeBlocks`, exact pair cover). For a row `r`, the sets `J` of three columns on which
some row of `E` agrees with `r` are counted by `T(X_r)` (disjoint union over `e ∈ E` of the
3-subsets of the agreement set), so there are at least `L` of them (`triplesLemma`). For every
`J`, `q³ − q²` symbol triples are not covered by `E`; each is covered by a row outside `E` that is
not covered by `E` on `J`. Double counting gives `B (q³ − q²) ≤ (N − q²)(B − L)`, and the
arithmetic gives `N ≥ q³ + D(q)`.
-/
module

public import Mathlib
public import Can464.DSmallChallenge
public import Can464.DSmallTriples
public import Can464.DSmallCut
public import Can464.K3CouplingChain

@[expose] public section

namespace Can464.DSmall

open Finset

variable {N q : ℕ} {A : Fin N → Fin (q + 2) → Fin q}

/-! ### L8: the plane of an index-one orthogonal array -/

/-- Lines of the plane: the row blocks of `E` and the axes. -/
def planeBlocks (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) :
    ({e // e ∈ E} ⊕ Fin (q + 1)) → Finset (K3Coupling.Pt q)
  | Sum.inl e => K3Coupling.rowBlock A e.1
  | Sum.inr i => K3Coupling.axisBlock i

theorem card_planeBlocks (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N))
    (b : {e // e ∈ E} ⊕ Fin (q + 1)) : (planeBlocks A E b).card = q + 1 := by
  rcases b with e | i
  · simp [planeBlocks, K3Coupling.rowBlock]
  · simp only [planeBlocks, K3Coupling.axisBlock]
    rw [card_cons, card_map, card_univ, Fintype.card_fin]

/-- Two different points of the same column lie on its axis only. -/
theorem plane_same_column {E : Finset (Fin N)} (i : Fin (q + 1)) {a b : Fin q} (hab : a ≠ b)
    (c : {e // e ∈ E} ⊕ Fin (q + 1))
    (h1 : some (i, a) ∈ planeBlocks A E c) (h2 : some (i, b) ∈ planeBlocks A E c) :
    c = Sum.inr i := by
  rcases c with e | j
  · exact absurd (((K3Coupling.some_mem_rowBlock A e.1 i a).mp h1).symm.trans
      ((K3Coupling.some_mem_rowBlock A e.1 i b).mp h2)) hab
  · rw [(K3Coupling.some_mem_axisBlock j i a).mp h1]

/-- The plane: every pair of different points lies on exactly one line. -/
theorem plane_exact {E : Finset (Fin N)} (hOA : IsOAE A E) (p p' : K3Coupling.Pt q)
    (h : p ≠ p') : ∃! c, p ∈ planeBlocks A E c ∧ p' ∈ planeBlocks A E c := by
  have hnone : ∀ (i : Fin (q + 1)) (a : Fin q) (c : {e // e ∈ E} ⊕ Fin (q + 1)),
      none ∈ planeBlocks A E c → some (i, a) ∈ planeBlocks A E c → c = Sum.inr i := by
    intro i a c h1 h2
    rcases c with e | j
    · exact absurd h1 (K3Coupling.none_notMem_rowBlock A e.1)
    · rw [(K3Coupling.some_mem_axisBlock j i a).mp h2]
  rcases p with _ | ⟨i, a⟩ <;> rcases p' with _ | ⟨i', b⟩
  · exact absurd rfl h
  · exact ⟨Sum.inr i', ⟨K3Coupling.none_mem_axisBlock i',
      (K3Coupling.some_mem_axisBlock i' i' b).mpr rfl⟩, fun c hc => hnone i' b c hc.1 hc.2⟩
  · exact ⟨Sum.inr i, ⟨(K3Coupling.some_mem_axisBlock i i a).mpr rfl,
      K3Coupling.none_mem_axisBlock i⟩, fun c hc => hnone i a c hc.2 hc.1⟩
  · by_cases hii : i = i'
    · subst hii
      have hab : a ≠ b := fun e => h (by rw [e])
      exact ⟨Sum.inr i, ⟨(K3Coupling.some_mem_axisBlock i i a).mpr rfl,
        (K3Coupling.some_mem_axisBlock i i b).mpr rfl⟩,
        fun c hc => plane_same_column i hab c hc.1 hc.2⟩
    · obtain ⟨e, ⟨he, h1, h2⟩, hu⟩ := hOA i i' hii a b
      refine ⟨Sum.inl ⟨e, he⟩, ⟨(K3Coupling.some_mem_rowBlock A e i a).mpr h1,
        (K3Coupling.some_mem_rowBlock A e i' b).mpr h2⟩, ?_⟩
      rintro c ⟨hc1, hc2⟩
      rcases c with e' | j
      · have := hu e'.1 ⟨e'.2, (K3Coupling.some_mem_rowBlock A e'.1 i a).mp hc1,
          (K3Coupling.some_mem_rowBlock A e'.1 i' b).mp hc2⟩
        exact congrArg Sum.inl (Subtype.ext this)
      · exact absurd (((K3Coupling.some_mem_axisBlock j i a).mp hc1).trans
          ((K3Coupling.some_mem_axisBlock j i' b).mp hc2).symm) hii

/-- Agreement set of the rows `r`, `e` on the columns `i.succ`. -/
def agreeSet (A : Fin N → Fin (q + 2) → Fin q) (r e : Fin N) : Finset (Fin (q + 1)) :=
  univ.filter fun i => A e i.succ = A r i.succ

/-- `|L_e ∩ X_r|` is the number of columns `≠ 0` where `e` and `r` agree. -/
theorem card_rowBlock_inter_transversal (A : Fin N → Fin (q + 2) → Fin q) (r e : Fin N) :
    (K3Coupling.rowBlock A e ∩ K3Coupling.transversal A r).card = (agreeSet A r e).card := by
  rw [← filter_mem_eq_inter, K3Coupling.rowBlock, filter_map, card_map, agreeSet]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  exact (K3Coupling.some_mem_transversal A r i (A e i.succ)).trans eq_comm

/-- `T(X_r) = Σ_{e ∈ E} C(|agree(r, e)|, 3)` in the plane. -/
theorem plane_triples (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) (r : Fin N) :
    transversalTriples (planeBlocks A E) (K3Coupling.transversal A r)
      = ∑ e ∈ E, ((agreeSet A r e).card).choose 3 := by
  unfold transversalTriples
  rw [Fintype.sum_sum_type]
  have h23 : (2 : ℕ).choose 3 = 0 := by decide
  simp only [planeBlocks, K3Coupling.card_axisBlock_inter, h23, sum_const_zero, add_zero,
    card_rowBlock_inter_transversal]
  exact sum_coe_sort E fun e => ((agreeSet A r e).card).choose 3

/-- **L9 applied**: `Σ_{e ∈ E} C(|agree(r, e)|, 3) ≥ L` for every row `r`. -/
theorem triples_ge {E : Finset (Fin N)} (hOA : IsOAE A E) (hodd : Odd q) (hq3 : 3 ≤ q)
    (r : Fin N) : tripleL q ≤ ∑ e ∈ E, ((agreeSet A r e).card).choose 3 := by
  rw [← plane_triples]
  exact triplesLemma (K3Coupling.Pt q) _ q (planeBlocks A E) (K3Coupling.transversal A r) hodd
    hq3 (K3Coupling.card_Pt q) (card_planeBlocks A E) (plane_exact hOA)
    (K3Coupling.card_transversal A r)

/-! ### L8: covered column triples of a row -/

/-- Two rows of `E` that agree on two different columns `≠ 0` are equal. -/
theorem oa_unique {E : Finset (Fin N)} (hOA : IsOAE A E) {e e' : Fin N} (he : e ∈ E)
    (he' : e' ∈ E) {i i' : Fin (q + 1)} (hii : i ≠ i') (h1 : A e i.succ = A e' i.succ)
    (h2 : A e i'.succ = A e' i'.succ) : e = e' := by
  obtain ⟨_, _, hu⟩ := hOA i i' hii (A e i.succ) (A e i'.succ)
  exact (hu e ⟨he, rfl, rfl⟩).trans (hu e' ⟨he', h1.symm, h2.symm⟩).symm

theorem exists_two {J : Finset (Fin (q + 1))} (hJ : J.card = 3) :
    ∃ i ∈ J, ∃ i' ∈ J, i ≠ i' := by
  obtain ⟨i, hi, i', hi', h⟩ := one_lt_card.mp (by omega : 1 < J.card)
  exact ⟨i, hi, i', hi', h⟩

/-- The 3-sets `J` of columns `≠ 0` on which some row of `E` agrees with `r`. -/
def coveredJ (A : Fin N → Fin (q + 2) → Fin q) (E : Finset (Fin N)) (r : Fin N) :
    Finset (Finset (Fin (q + 1))) :=
  (powersetCard 3 univ).filter fun J => ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ

theorem card_coveredJ {E : Finset (Fin N)} (hOA : IsOAE A E) (r : Fin N) :
    (coveredJ A E r).card = ∑ e ∈ E, ((agreeSet A r e).card).choose 3 := by
  have hset : coveredJ A E r = E.biUnion fun e => powersetCard 3 (agreeSet A r e) := by
    ext J
    simp only [coveredJ, mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion,
      agreeSet]
    constructor
    · rintro ⟨hJ, e, he, hag⟩
      exact ⟨e, he, fun i hi => by simp [hag i hi], hJ⟩
    · rintro ⟨e, he, hsub, hJ⟩
      exact ⟨hJ, e, he, fun i hi => by simpa using hsub hi⟩
  rw [hset, card_biUnion]
  · simp [card_powersetCard]
  · intro e he e' he' hne
    rw [Function.onFun, disjoint_left]
    intro J hJ hJ'
    rw [mem_powersetCard] at hJ hJ'
    obtain ⟨i, hi, i', hi', hii⟩ := exists_two hJ.2
    have a1 := (mem_filter.mp (hJ.1 hi)).2
    have a2 := (mem_filter.mp (hJ.1 hi')).2
    have b1 := (mem_filter.mp (hJ'.1 hi)).2
    have b2 := (mem_filter.mp (hJ'.1 hi')).2
    exact hne (oa_unique hOA he he' hii (a1.trans b1.symm) (a2.trans b2.symm))

/-! ### L10: missing cells -/

/-- Restriction of a row to a set `J` of columns `≠ 0`. -/
def res (A : Fin N → Fin (q + 2) → Fin q) (J : Finset (Fin (q + 1))) (r : Fin N) :
    J → Fin q :=
  fun c => A r c.1.succ

/-- Every symbol assignment on three columns `≠ 0` is realized by a row (strength 3). -/
theorem exists_res (hA : IsCoveringArray N 3 (q + 2) q A) {J : Finset (Fin (q + 1))}
    (hJ : J.card = 3) (u : J → Fin q) : ∃ r, res A J r = u := by
  let T : Finset (Fin (q + 2)) := J.map (Fin.succEmb (q + 1))
  have hT : T.card = 3 := by simp [T, hJ]
  have hpre : ∀ c : T, ∃ j ∈ J, Fin.succEmb (q + 1) j = c.1 := fun c => mem_map.mp c.2
  let u' : T → Fin q := fun c => u ⟨(hpre c).choose, (hpre c).choose_spec.1⟩
  obtain ⟨r, hr⟩ := hA T hT u'
  refine ⟨r, funext fun j => ?_⟩
  have hjT : j.1.succ ∈ T := mem_map_of_mem _ j.2
  have h := hr ⟨j.1.succ, hjT⟩
  have hch : (hpre ⟨j.1.succ, hjT⟩).choose = j.1 :=
    Fin.succ_injective _ (hpre ⟨j.1.succ, hjT⟩).choose_spec.2
  simp only [u'] at h
  rw [res, h]
  exact congrArg u (Subtype.ext hch)

/-- For each `J`, at least `q³ − q²` rows outside `E` are not covered by `E` on `J`. -/
theorem missing_le (hA : IsCoveringArray N 3 (q + 2) q A) {E : Finset (Fin N)}
    (hE : E.card = q ^ 2) (hOA : IsOAE A E) {J : Finset (Fin (q + 1))} (hJ : J.card = 3) :
    q ^ 3 - q ^ 2 ≤ ((univ \ E).filter fun r => ¬ ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).card := by
  have hinj : Set.InjOn (res A J) E := by
    intro e he e' he' h
    obtain ⟨i, hi, i', hi', hii⟩ := exists_two hJ
    exact oa_unique hOA he he' hii (congrFun h ⟨i, hi⟩) (congrFun h ⟨i', hi'⟩)
  have himg : (E.image (res A J)).card = q ^ 2 := by rw [card_image_of_injOn hinj, hE]
  have huniv : (univ : Finset (J → Fin q)).card = q ^ 3 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, hJ, Fintype.card_fin]
  have hsub : univ \ E.image (res A J) ⊆
      ((univ \ E).filter fun r => ¬ ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).image (res A J) := by
    intro u hu
    obtain ⟨r, hr⟩ := exists_res hA hJ u
    have hu' : u ∉ E.image (res A J) := (mem_sdiff.mp hu).2
    refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ r, fun hrE => ?_⟩, ?_⟩, hr⟩
    · exact hu' (mem_image.mpr ⟨r, hrE, hr⟩)
    · rintro ⟨e, he, hag⟩
      refine hu' (mem_image.mpr ⟨e, he, ?_⟩)
      rw [← hr]
      funext c
      exact hag c.1 c.2
  calc q ^ 3 - q ^ 2 = (univ \ E.image (res A J)).card := by
        rw [card_sdiff_of_subset (subset_univ _), huniv, himg]
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le

/-- **L10**: `B (q³ − q²) ≤ (N − q²)(B − L)`. -/
theorem count_bound (hA : IsCoveringArray N 3 (q + 2) q A) (hodd : Odd q) (hq3 : 3 ≤ q)
    {E : Finset (Fin N)} (hE : E.card = q ^ 2) (hOA : IsOAE A E) :
    (q + 1).choose 3 * (q ^ 3 - q ^ 2) ≤ (N - q ^ 2) * ((q + 1).choose 3 - tripleL q) := by
  set P3 : Finset (Finset (Fin (q + 1))) := powersetCard 3 univ with hP3
  have hcardP3 : P3.card = (q + 1).choose 3 := by simp [P3]
  -- rows outside `E`, and for each the 3-sets not covered by `E`
  have hrow : ∀ r, (P3.filter fun J => ¬ ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).card
      ≤ (q + 1).choose 3 - tripleL q := by
    intro r
    have hsplit := card_filter_add_card_filter_not
      (s := P3) (fun J => ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ)
    have hcov : (P3.filter fun J => ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).card
        = (coveredJ A E r).card := rfl
    have hL := triples_ge hOA hodd hq3 r
    rw [hcov, card_coveredJ hOA r] at hsplit
    omega
  calc (q + 1).choose 3 * (q ^ 3 - q ^ 2)
      = ∑ _J ∈ P3, (q ^ 3 - q ^ 2) := by rw [sum_const, hcardP3, smul_eq_mul]
    _ ≤ ∑ J ∈ P3, ((univ \ E).filter fun r =>
          ¬ ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).card :=
        sum_le_sum fun J hJ => missing_le hA hE hOA (mem_powersetCard.mp hJ).2
    _ = ∑ r ∈ univ \ E, (P3.filter fun J =>
          ¬ ∃ e ∈ E, ∀ i ∈ J, A e i.succ = A r i.succ).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _r ∈ univ \ E, ((q + 1).choose 3 - tripleL q) := sum_le_sum fun r _ => hrow r
    _ = (N - q ^ 2) * ((q + 1).choose 3 - tripleL q) := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
          Fintype.card_fin, hE]

/-! ### L11: arithmetic -/

theorem six_choose_three (q : ℕ) : 6 * (q + 1).choose 3 = (q + 1) * q * (q - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (q + 1) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  rcases q with _ | q
  · decide
  · simp only [Nat.add_sub_cancel] at h ⊢
    nlinarith [h]

theorem tripleL_lt (hq3 : 3 ≤ q) : tripleL q < (q + 1).choose 3 := by
  have h := six_choose_three q
  unfold tripleL
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have : (m + 3 + 1) * (m + 3) * (m + 3 - 1) = (m + 4) * (m + 3) * (m + 2) := by
    congr 1
  rw [this] at h
  have : (m + 3 + 3) / 4 ≤ m + 3 := by omega
  by_contra hc
  have hB : (m + 3 + 1).choose 3 ≤ m + 3 := by omega
  have h' : (m + 4) * (m + 3) * (m + 2) ≤ 6 * (m + 3) := by rw [← h]; omega
  nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem ceilDiv_le {a b d : ℕ} (hb : 0 < b) (h : a ≤ d * b) : ceilDiv a b ≤ d := by
  unfold ceilDiv
  have : (a + b - 1) / b < d + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, add_mul, one_mul]
    generalize d * b = t at h ⊢
    omega
  omega

/-- From the count: `Q·L ≤ (N − q³)(B − L)` with `Q = q²(q − 1)`. -/
theorem excess_bound (hA : IsCoveringArray N 3 (q + 2) q A) (hodd : Odd q) (hq3 : 3 ≤ q)
    {E : Finset (Fin N)} (hE : E.card = q ^ 2) (hOA : IsOAE A E) :
    q ^ 2 * (q - 1) * tripleL q ≤ (N - q ^ 3) * ((q + 1).choose 3 - tripleL q) := by
  have hc := count_bound hA hodd hq3 hE hOA
  have hN := cube_le hA (by omega)
  have hL := tripleL_lt hq3
  have hQ : q ^ 3 - q ^ 2 = q ^ 2 * (q - 1) := by
    rw [Nat.mul_sub_one, ← pow_succ]
  rw [hQ] at hc
  obtain ⟨b, hb⟩ : ∃ b, (q + 1).choose 3 = b + tripleL q := ⟨_, (Nat.sub_add_cancel hL.le).symm⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = q ^ 3 + d := ⟨N - q ^ 3, by omega⟩
  have h1 : q ^ 3 + d - q ^ 2 = q ^ 2 * (q - 1) + d := by
    have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hb, Nat.add_sub_cancel] at hc ⊢
  rw [h1] at hc
  rw [Nat.add_sub_cancel_left]
  generalize q ^ 2 * (q - 1) = Q at hc ⊢
  nlinarith

/-- **Theorem D** (statement `SatzD`). -/
theorem satzD : SatzD := by
  intro q N A hF hodd hq3 hA
  have hN := cube_le hA (by omega)
  by_cases h2q : q ^ 3 + 2 * q ≤ N
  · exact le_trans (by have := min_le_left (2 * q) (ceilDiv (q ^ 2 * (q - 1) * tripleL q)
      ((q + 1).choose 3 - tripleL q)); unfold dBound; omega) h2q
  · obtain ⟨E, hE, hOA⟩ := exists_oa hA (by omega) hF (by omega)
    have hb := excess_bound hA hodd hq3 hE hOA
    have hL := tripleL_lt hq3
    have hc := ceilDiv_le (Nat.sub_pos_of_lt hL) hb
    have := min_le_right (2 * q) (ceilDiv (q ^ 2 * (q - 1) * tripleL q)
      ((q + 1).choose 3 - tripleL q))
    unfold dBound
    omega

/-- **Füredi-free version** (statement `SatzDFree`). -/
theorem satzDFree : SatzDFree := by
  intro q N A hodd hq3 hA
  have hN := cube_le hA (by omega)
  by_contra hlt
  obtain ⟨E, hE, hOA⟩ := exists_oa_free hA (by omega) (by omega)
  have hb := excess_bound hA hodd hq3 hE hOA
  have hL := tripleL_lt hq3
  have h6 := six_choose_three q
  have h4 : q ≤ 4 * tripleL q := by unfold tripleL; omega
  obtain ⟨d, rfl⟩ : ∃ d, N = q ^ 3 + d := ⟨N - q ^ 3, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb
  have hd : d + 1 ≤ q := by omega
  obtain ⟨b, hbB⟩ : ∃ b, (q + 1).choose 3 = b + tripleL q :=
    ⟨_, (Nat.sub_add_cancel hL.le).symm⟩
  rw [hbB, Nat.add_sub_cancel] at hb
  rw [hbB] at h6
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  rw [e1] at hb h6
  -- `(m + 2)(m + 3)² L ≤ d b ≤ (m + 2) b`, so `(m + 3)² L ≤ b`; with `6(b + L) = (m+4)(m+3)(m+2)`
  -- and `4L ≥ m + 3` this gives `6(m + 3)³ ≤ 4(m + 4)(m + 3)(m + 2)`, which is false
  have hdb : d * b ≤ (m + 2) * b := Nat.mul_le_mul_right b (by omega)
  have h7 : (m + 3) ^ 2 * tripleL (m + 3) ≤ b := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m + 2)
    calc (m + 2) * ((m + 3) ^ 2 * tripleL (m + 3))
        = (m + 3) ^ 2 * (m + 2) * tripleL (m + 3) := by ring
      _ ≤ (m + 2) * b := hb.trans hdb
  have h8 : (m + 3) ^ 2 * (m + 3) ≤ (m + 3) ^ 2 * (4 * tripleL (m + 3)) :=
    Nat.mul_le_mul_left _ h4
  nlinarith [h6, h7, h8]

end Can464.DSmall
