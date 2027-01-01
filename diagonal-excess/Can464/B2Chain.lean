/-
Scaffold for the prose chain B2 (round 8 of stage 3).

Source: `ziele/can-464/behauptungen/b2-symbolschnitt-t-t2-q.md` (version 2). One Lean statement
per Glied 1 to 11 (some Glieder have several parts). Round 8 left all proofs open; round 9 proved
Glieder 1 to 3, round 10 Glieder 4 to 8, round 11 Glieder 9 to 11. Helper lemmas stand in their
own sections before the Glieder that use them; `glied8_inj` is Glied 8 for distinct rows. The
statements are unchanged since round 8. The theorem `b2_bound_of_glieder` at the end shows that
Glied 1 and Glied 11 together give the statement `Can464.b2_bound` of `Challenge.lean`.

Conventions as in `Challenge.lean`: rows are indexed (`Fin N`), repeated rows are allowed unless a
statement assumes `Function.Injective`, all inequalities are over `ℤ`.

Notation of B2 used below: the cut has `n` columns, `s = q − 1`, `J = C(n, 2)`,
`ρ(u) = u mod s`, `P(u) = ρ(u) (s − ρ(u))`, `G(u) = (q J − n s) u − J P(u)`.
-/
module

public import Can464.Challenge

@[expose] public section

namespace Can464.B2

open Finset

/-! ### Glied 0 and 1: projections -/

/-- `m_{T,u}` (Glied 1): the number of row indices `i` with `w_i|_T = u`. -/
def mult {P h q : ℕ} (A : Fin P → Fin h → Fin q) (T : Finset (Fin h)) (u : T → Fin q) : ℕ :=
  (univ.filter fun i => ∀ c : T, A i c = u c).card

/-- Row index `i` is the first occurrence of its `T`-tuple (in the order of `Fin P`). -/
abbrev IsFirst {P h q : ℕ} (A : Fin P → Fin h → Fin q) (T : Finset (Fin h)) (i : Fin P) :
    Prop :=
  ∀ j : Fin P, j < i → ¬ ∀ c : T, A j c = A i c

/-- **Glied 1.** In a `CA(P; v, h, q)` and for a fixed `v`-set `T`: every `T`-tuple occurs,
the excess `∑ (m_{T,u} − 1)` is `P − q ^ v`, exactly `P − q ^ v` indices are not the first
occurrence of their `T`-tuple, and `q ^ v ≤ P`. -/
theorem glied1 {P v h q : ℕ} (A : Fin P → Fin h → Fin q) (hA : IsCoveringArray P v h q A)
    (T : Finset (Fin h)) (hT : T.card = v) :
    (∀ u : T → Fin q, 1 ≤ mult A T u) ∧
      ∑ u : T → Fin q, ((mult A T u : ℤ) - 1) = (P : ℤ) - (q : ℤ) ^ v ∧
      ((univ.filter fun i => ¬ IsFirst A T i).card : ℤ) = (P : ℤ) - (q : ℤ) ^ v ∧
      q ^ v ≤ P := by
  classical
  -- the tuple of a row on `T`
  set f : Fin P → (T → Fin q) := fun i c => A i c with hf
  have hmult : ∀ u, mult A T u = (univ.filter fun i => f i = u).card := by
    intro u; unfold mult; congr 1
  have hcardU : Fintype.card (T → Fin q) = q ^ v := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hT]
  have hpos : ∀ u : T → Fin q, 1 ≤ mult A T u := by
    intro u
    obtain ⟨i, hi⟩ := hA T hT u
    rw [hmult, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨i, by simp only [mem_filter, mem_univ, true_and, hf]; funext c; exact hi c⟩
  have hsum : ∑ u : T → Fin q, mult A T u = P := by
    simp_rw [hmult]
    rw [← Finset.card_eq_sum_card_fiberwise (by intro i _; simp)]
    simp
  -- first occurrences correspond to tuples
  have hfirst : (univ.filter fun i => IsFirst A T i).card = q ^ v := by
    rw [← hcardU, ← Finset.card_univ]
    refine Finset.card_bij (fun i _ => f i) (by simp) ?_ ?_
    · intro i hi j hj hij
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have hij' : ∀ c : T, A i c = A j c := fun c => congrFun hij c
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hj i h hij'
      · exact hi j h (fun c => (hij' c).symm)
    · intro u _
      have hne : (univ.filter fun i => f i = u).Nonempty := by
        rw [← Finset.card_pos, ← hmult]; exact hpos u
      refine ⟨(univ.filter fun i => f i = u).min' hne, ?_, ?_⟩
      · have hm := Finset.min'_mem _ hne
        simp only [mem_filter, mem_univ, true_and] at hm ⊢
        intro j hj hjeq
        have : f j = u := by rw [← hm]; funext c; exact hjeq c
        exact absurd (Finset.min'_le _ j (by simp [this])) (not_le.mpr hj)
      · exact (mem_filter.mp (Finset.min'_mem _ hne)).2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin P))) (fun i => IsFirst A T i)
  rw [Finset.card_univ, Fintype.card_fin, hfirst] at hsplit
  have hle : q ^ v ≤ P := by omega
  refine ⟨hpos, ?_, ?_, hle⟩
  · rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_sum, hsum]; push_cast; ring
  · have : (univ.filter fun i => ¬ IsFirst A T i).card = P - q ^ v := by omega
    rw [this]; push_cast [hle]; ring

/-! ### Glied 2: monotonicity -/

/-- `P(u) = ρ(u) (s − ρ(u))` with `s = q − 1`, `ρ(u) = u mod s` (Glied 2). -/
def Pfun (q : ℕ) (u : ℤ) : ℤ :=
  let s : ℤ := (q : ℤ) - 1
  (u % s) * (s - u % s)

/-- `G(u) = (q J − n s) u − J P(u)` with `s = q − 1`, `J = C(n, 2)` (Glied 2). -/
def Gfun (n q : ℕ) (u : ℤ) : ℤ :=
  let s : ℤ := (q : ℤ) - 1
  let J : ℤ := (n.choose 2 : ℕ)
  ((q : ℤ) * J - (n : ℤ) * s) * u - J * Pfun q u

theorem choose_two_mul_two (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = n * ((n : ℤ) - 1) := by
  have h : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | n
  · simp
  · have h' : ((n + 1).choose 2 * 2 : ℕ) = (n + 1) * n := by simpa using h
    have := congrArg (fun m : ℕ => (m : ℤ)) h'
    push_cast at this ⊢; linarith

/-- `P(u + 1) − P(u) ≤ s − 1`. -/
theorem pfun_succ_sub_le (q : ℕ) (hq : 2 ≤ q) (u : ℤ) :
    Pfun q (u + 1) - Pfun q u ≤ (q : ℤ) - 2 := by
  unfold Pfun
  simp only
  set s : ℤ := (q : ℤ) - 1 with hs
  have hs0 : 0 < s := by omega
  have h1 : (u + 1) % s = (u % s + 1) % s := (Int.emod_add_emod u s 1).symm
  have ha0 := Int.emod_nonneg u hs0.ne'
  have ha1 := Int.emod_lt_of_pos u hs0
  rw [h1]
  set a := u % s
  rcases lt_or_eq_of_le (show a + 1 ≤ s by omega) with h | h
  · rw [Int.emod_eq_of_lt (by omega) h]; nlinarith
  · rw [h, Int.emod_self]; nlinarith


/-- **Glied 2**, first part. For `n − 1 ≥ q ≥ 2` and `u ≥ 0`:
`G(u + 1) − G(u) ≥ 2J − ns = n (n − q) ≥ n`. -/
theorem glied2_step (n q : ℕ) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) (u : ℤ) (hu : 0 ≤ u) :
    (n : ℤ) * ((n : ℤ) - q) ≤ Gfun n q (u + 1) - Gfun n q u ∧
      (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) - q) := by
  have _ := hu
  have hP := pfun_succ_sub_le q hq u
  have hJ := choose_two_mul_two n
  have hJ0 : (0 : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) := by positivity
  have hq' : (q : ℤ) + 1 ≤ n := by exact_mod_cast hqn
  refine ⟨?_, ?_⟩
  · unfold Gfun; simp only
    nlinarith [mul_le_mul_of_nonneg_left hP hJ0]
  · nlinarith

/-- **Glied 2**, link to (1): the left-hand side of (1) is `A(x) = t x + G(⌊x / q⌋)` with
`n = t + 1`. -/
theorem lhsB2_eq (t q : ℕ) (x : ℤ) :
    lhsB2 t q x = (t : ℤ) * x + Gfun (t + 1) q (x / (q : ℤ)) := by
  unfold lhsB2 Gfun Pfun; push_cast; ring

theorem ediv_succ (q : ℕ) (hq : 2 ≤ q) (x : ℤ) :
    (x + 1) / (q : ℤ) = x / q ∨ (x + 1) / (q : ℤ) = x / q + 1 := by
  have hq0 : (0 : ℤ) < q := by omega
  have a1 := Int.ediv_mul_le x hq0.ne'
  have a2 := Int.lt_mul_ediv_self_add (x := x) hq0
  have b1 := Int.ediv_mul_le (x + 1) hq0.ne'
  have b2 := Int.lt_mul_ediv_self_add (x := x + 1) hq0
  have c1 : x / (q : ℤ) ≤ (x + 1) / q := by
    by_contra h; rw [not_le] at h
    have : ((x + 1) / q + 1) * (q : ℤ) ≤ x / q * q := mul_le_mul_of_nonneg_right (by omega) hq0.le
    nlinarith
  have c2 : (x + 1) / (q : ℤ) ≤ x / q + 1 := by
    by_contra h; rw [not_le] at h
    have : (x / q + 2) * (q : ℤ) ≤ (x + 1) / q * q := mul_le_mul_of_nonneg_right (by omega) hq0.le
    nlinarith
  omega

/-- **Glied 2**, second part. For `t ≥ q ≥ 2` and `x ≥ 0`: `A(x + 1) − A(x) ≥ t`. -/
theorem glied2_lhs (t q : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) (x : ℤ) (hx : 0 ≤ x) :
    (t : ℤ) ≤ lhsB2 t q (x + 1) - lhsB2 t q x := by
  rw [lhsB2_eq, lhsB2_eq]
  rcases ediv_succ q hq x with h | h
  · rw [h]; ring_nf; rfl
  · rw [h]
    obtain ⟨h1, h2⟩ := glied2_step (t + 1) q hq (by omega) (x / q)
      (Int.ediv_nonneg hx (by positivity))
    push_cast at h1 h2
    have : (0:ℤ) ≤ (t + 1) * ((t + 1) - q) := by nlinarith
    linarith

/-! ### Glied 0: holes, axis lines, faces (array of the face computation, `n` columns) -/

/-- The holes: words of `Q^n` at Hamming distance `≥ 2` from every row (Glied 0, `H` is the
number of holes). Depends only on the set of row words. -/
def holes {M n q : ℕ} (B : Fin M → Fin n → Fin q) : Finset (Fin n → Fin q) :=
  univ.filter fun w => ∀ i : Fin M, 1 < hammingDist w (B i)

/-- An axis line: a free position `p` and fixed values at all other positions (Glied 0). -/
abbrev Line (n q : ℕ) := Σ p : Fin n, ({i : Fin n // i ≠ p} → Fin q)

/-- The word `v` lies on the line `g`. -/
abbrev OnLine {n q : ℕ} (g : Line n q) (v : Fin n → Fin q) : Prop :=
  ∀ i : {i : Fin n // i ≠ g.1}, v i = g.2 i

/-- The occupancy `c_g`: number of row indices whose word lies on `g`. -/
def occ {M n q : ℕ} (B : Fin M → Fin n → Fin q) (g : Line n q) : ℕ :=
  (univ.filter fun i => OnLine g (B i)).card

/-- `L = ∑_{g, c_g > 0} (c_g − 1)` (Glied 0). -/
def Lsum {M n q : ℕ} (B : Fin M → Fin n → Fin q) : ℤ :=
  ∑ g ∈ univ.filter (fun g : Line n q => 0 < occ B g), ((occ B g : ℤ) - 1)

/-- `d(w)`: number of occupied lines through `w` (Glied 0). -/
def deg {M n q : ℕ} (B : Fin M → Fin n → Fin q) (w : Fin n → Fin q) : ℕ :=
  (univ.filter fun g : Line n q => OnLine g w ∧ 0 < occ B g).card

/-- An orientation: a pair of free positions `p < h'` (Glied 0). -/
abbrev Orient (n : ℕ) := {pr : Fin n × Fin n // pr.1 < pr.2}

/-- A face: an orientation and fixed values at all other `n − 2` positions (Glied 0). -/
abbrev Face (n q : ℕ) := Σ o : Orient n, ({i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q)

/-- The word `v` lies in the face `F`. -/
abbrev OnFace {n q : ℕ} (F : Face n q) (v : Fin n → Fin q) : Prop :=
  ∀ i : {i : Fin n // i ≠ F.1.1.1 ∧ i ≠ F.1.1.2}, v i = F.2 i

/-- The row indices in the face `F`. -/
def faceRows {M n q : ℕ} (B : Fin M → Fin n → Fin q) (F : Face n q) : Finset (Fin M) :=
  univ.filter fun i => OnFace F (B i)

/-- `m_F`: number of row indices in `F`. -/
def mF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (F : Face n q) : ℕ :=
  (faceRows B F).card

/-- `a_F`: number of values used at the first free position `p` by the rows in `F`. -/
def aF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (F : Face n q) : ℕ :=
  ((faceRows B F).image fun i => B i F.1.1.1).card

/-- `b_F`: number of values used at the second free position `h'` by the rows in `F`. -/
def bF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (F : Face n q) : ℕ :=
  ((faceRows B F).image fun i => B i F.1.1.2).card

/-- The right-hand side of (2) as a function of `e = M − q ^ (n − 2)`:
`q ^ n − (1 + n s) M + J (q e − P(e))`. -/
def holeRhs (n q : ℕ) (e : ℤ) : ℤ :=
  let s : ℤ := (q : ℤ) - 1
  let J : ℤ := (n.choose 2 : ℕ)
  (q : ℤ) ^ n - (1 + (n : ℤ) * s) * ((q : ℤ) ^ (n - 2) + e) + J * ((q : ℤ) * e - Pfun q e)

/-! ### Glied 3: reduction to distinct rows -/

/-- **Glied 3**, deleting repeated rows: there is an array with distinct rows, the same set of
row words, at most as many rows and the same strength. -/
theorem glied3_dedup {N v h q : ℕ} (A : Fin N → Fin h → Fin q)
    (hA : IsCoveringArray N v h q A) :
    ∃ (N' : ℕ) (B : Fin N' → Fin h → Fin q), Function.Injective B ∧
      Set.range B = Set.range A ∧ N' ≤ N ∧ IsCoveringArray N' v h q B := by
  classical
  set S : Finset (Fin h → Fin q) := univ.image A with hS
  refine ⟨S.card, fun j => (S.equivFin.symm j : Fin h → Fin q), ?_, ?_, ?_, ?_⟩
  · intro j j' hjj
    exact S.equivFin.symm.injective (Subtype.ext hjj)
  · ext w
    constructor
    · rintro ⟨j, rfl⟩
      have := (S.equivFin.symm j).2
      simp only [hS, mem_image, mem_univ, true_and] at this
      exact this
    · rintro ⟨i, rfl⟩
      have hm : A i ∈ S := by simp [hS]
      exact ⟨S.equivFin ⟨A i, hm⟩, by simp⟩
  · simpa using Finset.card_image_le (s := (univ : Finset (Fin N))) (f := A)
  · intro T hT u
    obtain ⟨i, hi⟩ := hA T hT u
    have hm : A i ∈ S := by simp [hS]
    exact ⟨S.equivFin ⟨A i, hm⟩, by simpa using hi⟩

/-- **Glied 3**, the holes depend only on the set of row words (`U` and `H` unchanged). -/
theorem glied3_holes {M M' n q : ℕ} (A : Fin M → Fin n → Fin q) (B : Fin M' → Fin n → Fin q)
    (h : Set.range B = Set.range A) : holes B = holes A := by
  ext w
  simp only [holes, mem_filter, mem_univ, true_and]
  constructor
  · intro hw i
    obtain ⟨j, hj⟩ : A i ∈ Set.range B := h ▸ ⟨i, rfl⟩
    rw [← hj]; exact hw j
  · intro hw j
    obtain ⟨i, hi⟩ : B j ∈ Set.range A := h ▸ ⟨j, rfl⟩
    rw [← hi]; exact hw i

/-- A function on `ℤ` whose steps are `≥ 0` from `a` on is monotone from `a` on. -/
theorem mono_of_step {f : ℤ → ℤ} {a : ℤ} (hf : ∀ x, a ≤ x → f x ≤ f (x + 1)) (x x' : ℤ)
    (h0 : a ≤ x') (hle : x' ≤ x) : f x' ≤ f x := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hx : x = x' + k := by omega
  subst hx
  clear hk hle
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf (x' + k) (by omega)
    push_cast at this ⊢
    rw [← add_assoc]; exact le_trans ih this

/-- **Glied 3**, transfer of (1): if `0 ≤ x' ≤ x` and (1) holds at `x'`, then at `x`. -/
theorem glied3_lhs (t q : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) (x x' : ℤ) (h0 : 0 ≤ x')
    (hle : x' ≤ x) (h : dB2 t q ≤ (q : ℤ) * lhsB2 t q x') :
    dB2 t q ≤ (q : ℤ) * lhsB2 t q x := by
  have hm : lhsB2 t q x' ≤ lhsB2 t q x :=
    mono_of_step (f := lhsB2 t q) (a := 0)
      (fun y hy => by
        have := glied2_lhs t q hq hqt y hy
        have : (0 : ℤ) ≤ t := by positivity
        linarith)
      x x' h0 hle
  have : (q : ℤ) * lhsB2 t q x' ≤ (q : ℤ) * lhsB2 t q x :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  linarith

/-- **Glied 3**, the right-hand side of (2) equals `q^n − (1 + ns) q^(n−2) + G(e) − e`. -/
theorem holeRhs_eq (n q : ℕ) (e : ℤ) :
    holeRhs n q e =
      (q : ℤ) ^ n - (1 + (n : ℤ) * ((q : ℤ) - 1)) * (q : ℤ) ^ (n - 2) + Gfun n q e - e := by
  unfold holeRhs Gfun; ring

/-- **Glied 3**, transfer of (2): the right-hand side of (2) increases in `e ≥ 0`. -/
theorem glied3_holeRhs (n q : ℕ) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) (e e' : ℤ) (h0 : 0 ≤ e')
    (hle : e' ≤ e) : holeRhs n q e' ≤ holeRhs n q e := by
  refine mono_of_step (f := holeRhs n q) (a := 0) (fun y hy => ?_) e e' h0 hle
  obtain ⟨h1, h2⟩ := glied2_step n q hq hqn y hy
  rw [holeRhs_eq, holeRhs_eq]
  have : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith

/-! ### Helper lemmas for Glieder 4 to 8 (round 10) -/

/-- The line in direction `p` through `v`. -/
def lineOf {n q : ℕ} (p : Fin n) (v : Fin n → Fin q) : Line n q := ⟨p, fun i => v i.1⟩

theorem onLine_iff {n q : ℕ} (g : Line n q) (v : Fin n → Fin q) :
    OnLine g v ↔ lineOf g.1 v = g := by
  obtain ⟨p, c⟩ := g
  simp only [OnLine, lineOf, Sigma.mk.injEq, heq_eq_eq, true_and]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [← h]

theorem onLine_lineOf {n q : ℕ} (p : Fin n) (v : Fin n → Fin q) : OnLine (lineOf p v) v :=
  fun _ => rfl

theorem card_lines_through {n q : ℕ} (v : Fin n → Fin q) :
    (univ.filter fun g : Line n q => OnLine g v).card = n := by
  classical
  have : (univ.filter fun g : Line n q => OnLine g v) = univ.image (fun p => lineOf p v) := by
    ext g; simp only [mem_filter, mem_univ, true_and, mem_image, onLine_iff]
    exact ⟨fun h => ⟨g.1, h⟩, fun ⟨p, hp⟩ => by subst hp; rfl⟩
  rw [this, card_image_of_injective _ (fun p p' h => congrArg Sigma.fst h)]
  simp

theorem card_points_on_line {n q : ℕ} (g : Line n q) :
    (univ.filter fun w : Fin n → Fin q => OnLine g w).card = q := by
  classical
  refine (Finset.card_bij (t := (univ : Finset (Fin q))) (fun w _ => w g.1) (by simp) ?_ ?_).trans
    (by simp)
  · intro w hw w' hw' h
    simp only [mem_filter, mem_univ, true_and, OnLine] at hw hw'
    funext i
    by_cases hi : i = g.1
    · subst hi; exact h
    · rw [hw ⟨i, hi⟩, hw' ⟨i, hi⟩]
  · intro a _
    refine ⟨fun i => if h : i = g.1 then a else g.2 ⟨i, h⟩, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, OnLine]
    intro i; simp [i.2]

/-- `∑_g c_g = n M`. -/
theorem sum_occ {M n q : ℕ} (B : Fin M → Fin n → Fin q) :
    ∑ g : Line n q, occ B g = n * M := by
  classical
  unfold occ
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, card_lines_through]
  simp [mul_comm]

/-- `ℓ = n M − L`, without distinct rows. -/
theorem card_occ_lines {M n q : ℕ} (B : Fin M → Fin n → Fin q) :
    ((univ.filter fun g : Line n q => 0 < occ B g).card : ℤ) = (n : ℤ) * M - Lsum B := by
  classical
  have h1 : ∑ g ∈ univ.filter (fun g : Line n q => 0 < occ B g), (occ B g : ℤ) = (n : ℤ) * M := by
    rw [Finset.sum_filter_of_ne (fun g _ h => by
      rcases Nat.eq_zero_or_pos (occ B g) with h0 | h0
      · simp [h0] at h
      · exact h0)]
    exact_mod_cast sum_occ B
  unfold Lsum
  rw [Finset.sum_sub_distrib, h1]; simp

theorem hammingDist_le_one_of_onLine {n q : ℕ} {g : Line n q} {v w : Fin n → Fin q}
    (hv : OnLine g v) (hw : OnLine g w) : hammingDist v w ≤ 1 := by
  classical
  unfold hammingDist
  calc (univ.filter fun i => v i ≠ w i).card ≤ ({g.1} : Finset (Fin n)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [mem_singleton]
        by_contra h
        exact hi ((hv ⟨i, h⟩).trans (hw ⟨i, h⟩).symm)
    _ = 1 := card_singleton _

theorem deg_pos_iff {M n q : ℕ} (B : Fin M → Fin n → Fin q) (w : Fin n → Fin q) :
    0 < deg B w ↔ ∃ g : Line n q, OnLine g w ∧ 0 < occ B g := by
  unfold deg; rw [Finset.card_pos]
  simp [Finset.Nonempty]

theorem occ_pos_iff {M n q : ℕ} (B : Fin M → Fin n → Fin q) (g : Line n q) :
    0 < occ B g ↔ ∃ i, OnLine g (B i) := by
  unfold occ; rw [Finset.card_pos]; simp [Finset.Nonempty]

theorem mem_holes_iff {M n q : ℕ} (B : Fin M → Fin n → Fin q) (w : Fin n → Fin q) :
    w ∈ holes B ↔ w ∉ univ.image B ∧ deg B w = 0 := by
  classical
  simp only [holes, mem_filter, mem_univ, true_and, mem_image, not_exists]
  constructor
  · intro h
    refine ⟨fun i hi => by have := h i; rw [hi, hammingDist_self] at this; omega, ?_⟩
    by_contra hd
    obtain ⟨g, hg, ho⟩ := (deg_pos_iff B w).1 (Nat.pos_of_ne_zero hd)
    obtain ⟨i, hi⟩ := (occ_pos_iff B g).1 ho
    have := h i
    have := hammingDist_le_one_of_onLine hg hi
    omega
  · rintro ⟨hU, hd⟩ i
    by_contra hle
    rw [not_lt] at hle
    have hne : hammingDist w (B i) ≠ 0 := by
      rw [hammingDist_ne_zero]; exact fun h => hU i h.symm
    have h1 : hammingDist w (B i) = 1 := by omega
    unfold hammingDist at h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hagree : ∀ j, j ≠ p → w j = B i j := by
      intro j hj
      by_contra hne'
      have : j ∈ univ.filter fun j => w j ≠ B i j := by simp [hne']
      rw [hp, mem_singleton] at this; exact hj this
    have : 0 < deg B w := (deg_pos_iff B w).2 ⟨lineOf p w, onLine_lineOf p w,
      (occ_pos_iff B _).2 ⟨i, fun j => (hagree j.1 j.2).symm⟩⟩
    omega

theorem le_ite_add_choose_two (d : ℕ) : (d : ℤ) ≤ (if 0 < d then 1 else 0) + (d.choose 2 : ℕ) := by
  rcases d with _ | k
  · simp
  · have : k ≤ (k + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    simp only [Nat.succ_pos, ite_true]; push_cast; omega

/-- Values of `w` off the two free positions of the orientation `o`. -/
def projF {n q : ℕ} (o : Orient n) (w : Fin n → Fin q) :
    {i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q := fun i => w i.1

/-- Values of `w` off the position `d`. -/
def projL {n q : ℕ} (d : Fin n) (w : Fin n → Fin q) : {i : Fin n // i ≠ d} → Fin q :=
  fun i => w i.1

theorem onFace_iff {n q : ℕ} (o : Orient n) (c : {i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q)
    (v : Fin n → Fin q) : OnFace ⟨o, c⟩ v ↔ projF o v = c := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [← h]; rfl

theorem faceRows_eq {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n)
    (c : {i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q) :
    faceRows B ⟨o, c⟩ = univ.filter fun i => projF o (B i) = c := by
  ext i; simp only [faceRows, mem_filter, mem_univ, true_and]; exact onFace_iff o c (B i)

theorem card_face_index {n : ℕ} (o : Orient n) :
    Fintype.card {i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} = n - 2 := by
  classical
  rw [Fintype.card_subtype]
  have : (univ.filter fun i : Fin n => i ≠ o.1.1 ∧ i ≠ o.1.2) = univ \ {o.1.1, o.1.2} := by
    ext i; simp
  rw [this, card_sdiff_of_subset (subset_univ _), card_pair (ne_of_lt o.2)]
  simp

theorem sum_face {n q : ℕ} {β : Type*} [AddCommMonoid β] (f : Face n q → β) :
    ∑ F, f F = ∑ o : Orient n, ∑ c, f ⟨o, c⟩ := Fintype.sum_sigma f

theorem sum_mF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n) :
    ∑ c, mF B ⟨o, c⟩ = M := by
  classical
  simp_rw [mF, faceRows_eq]
  rw [← Finset.card_eq_sum_card_fiberwise (by intro i _; simp)]
  simp

/-- `C(|S|, 2)` counts the orientations with both positions in `S`. -/
theorem choose_two_card {n : ℕ} (S : Finset (Fin n)) :
    S.card.choose 2 = (univ.filter fun o : Orient n => o.1.1 ∈ S ∧ o.1.2 ∈ S).card := by
  classical
  rw [← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun o _ => ({o.1.1, o.1.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro o ho
    simp only [mem_filter, mem_univ, true_and] at ho
    rw [mem_powersetCard]
    exact ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [ho],
      card_pair (ne_of_lt o.2)⟩
  · intro o _ o' _ h
    have h1 : o.1.1 ∈ ({o'.1.1, o'.1.2} : Finset (Fin n)) := h ▸ (by simp)
    have h2 : o.1.2 ∈ ({o'.1.1, o'.1.2} : Finset (Fin n)) := h ▸ (by simp)
    have h3 : o'.1.1 ∈ ({o.1.1, o.1.2} : Finset (Fin n)) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    have ho := o.2; have ho' := o'.2
    apply Subtype.ext; apply Prod.ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> omega
  · intro t ht
    rw [mem_powersetCard] at ht
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 ht.2
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨⟨(x, y), h⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨ht.1 (by simp), ht.1 (by simp)⟩
    · refine ⟨⟨(y, x), h⟩, ?_, Finset.pair_comm _ _⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨ht.1 (by simp), ht.1 (by simp)⟩

theorem card_orient (n : ℕ) : Fintype.card (Orient n) = n.choose 2 := by
  classical
  have := choose_two_card (univ : Finset (Fin n))
  rw [Finset.filter_true_of_mem (by simp), card_univ, card_univ, Fintype.card_fin] at this
  exact this.symm

/-- `lineOcc p w`: the line in direction `p` through `w` is occupied. -/
abbrev lineOcc {M n q : ℕ} (B : Fin M → Fin n → Fin q) (p : Fin n) (w : Fin n → Fin q) : Prop :=
  0 < occ B (lineOf p w)

theorem lineOcc_iff {M n q : ℕ} (B : Fin M → Fin n → Fin q) (p : Fin n) (w : Fin n → Fin q) :
    lineOcc B p w ↔ ∃ i, ∀ j, j ≠ p → B i j = w j := by
  rw [lineOcc, occ_pos_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, fun j hj => hi ⟨j, hj⟩⟩, fun ⟨i, hi⟩ => ⟨i, fun j => hi j.1 j.2⟩⟩

theorem deg_eq_card {M n q : ℕ} (B : Fin M → Fin n → Fin q) (w : Fin n → Fin q) :
    deg B w = (univ.filter fun p => lineOcc B p w).card := by
  classical
  unfold deg
  refine Finset.card_bij (fun g _ => g.1) (by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      show 0 < occ B (lineOf g.1 w)
      rw [(onLine_iff g w).1 hg.1]; exact hg.2) ?_ ?_
  · intro g hg g' hg' h
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    rw [← (onLine_iff g w).1 hg.1, ← (onLine_iff g' w).1 hg'.1, h]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact ⟨lineOf p w, by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨onLine_lineOf p w, hp⟩, rfl⟩

/-- Count of the words with both lines of `o` occupied, in one face: `a_F b_F`. -/
theorem card_both_in_face {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n)
    (c : {i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q) :
    (univ.filter fun w : Fin n → Fin q =>
        projF o w = c ∧ (lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w)).card =
      aF B ⟨o, c⟩ * bF B ⟨o, c⟩ := by
  classical
  have hpq : o.1.1 ≠ o.1.2 := ne_of_lt o.2
  unfold aF bF
  rw [← card_product]
  simp only
  rw [faceRows_eq]
  refine Finset.card_bij (fun w _ => (w o.1.1, w o.1.2)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨hc, h1, h2⟩ := hw
    rw [lineOcc_iff] at h1 h2
    obtain ⟨i, hi⟩ := h2
    obtain ⟨i', hi'⟩ := h1
    simp only [mem_product, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨⟨i, ?_, hi _ hpq⟩, ⟨i', ?_, hi' _ hpq.symm⟩⟩
    · rw [← hc]; funext j; exact hi _ j.2.2
    · rw [← hc]; funext j; exact hi' _ j.2.1
  · intro w hw w' hw' h
    simp only [mem_filter, mem_univ, true_and] at hw hw'
    simp only [Prod.mk.injEq] at h
    funext j
    by_cases h1 : j = o.1.1
    · subst h1; exact h.1
    by_cases h2 : j = o.1.2
    · subst h2; exact h.2
    have := congrFun (hw.1.trans hw'.1.symm) ⟨j, h1, h2⟩
    exact this
  · rintro ⟨α, β⟩ hab
    simp only [mem_product, mem_image, mem_filter, mem_univ, true_and] at hab
    obtain ⟨⟨i, hi, hiα⟩, ⟨i', hi', hiβ⟩⟩ := hab
    let w : Fin n → Fin q := fun j =>
      if h1 : j = o.1.1 then α else if h2 : j = o.1.2 then β else c ⟨j, h1, h2⟩
    have hw1 : w o.1.1 = α := by simp [w]
    have hw2 : w o.1.2 = β := by simp [w, hpq.symm]
    have hwc : projF o w = c := by
      funext j; simp [projF, w, j.2.1, j.2.2]
    refine ⟨w, ?_, by simp [hw1, hw2]⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hwc, (lineOcc_iff B _ w).2 ⟨i', fun j hj => ?_⟩, (lineOcc_iff B _ w).2 ⟨i, fun j hj => ?_⟩⟩
    · by_cases h2 : j = o.1.2
      · subst h2; rw [hw2, hiβ]
      · have := congrFun hi' ⟨j, hj, h2⟩
        simp only [projF] at this; rw [this, ← hwc]; rfl
    · by_cases h1 : j = o.1.1
      · subst h1; rw [hw1, hiα]
      · have := congrFun hi ⟨j, h1, hj⟩
        simp only [projF] at this; rw [this, ← hwc]; rfl

theorem card_both {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n) :
    ((univ.filter fun w : Fin n → Fin q => lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w).card : ℤ) =
      ∑ c, (aF B ⟨o, c⟩ : ℤ) * bF B ⟨o, c⟩ := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := projF o) (t := univ) (by intro w _; simp)]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.filter_filter, ← Nat.cast_mul, ← card_both_in_face B o c]
  exact congrArg _ (congrArg _ (by ext w; simp only [mem_filter, mem_univ, true_and]; tauto))

theorem sum_card_image_fiber {ι α β : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [DecidableEq β] (f : ι → α) (g : ι → β) :
    ∑ a, ((univ.filter fun i => f i = a).image g).card =
      (univ.image fun i => (f i, g i)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by intro x _; simp)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have : ((univ.image fun i => (f i, g i)).filter fun x => x.1 = a) =
      ((univ.filter fun i => f i = a).image g).image (Prod.mk a) := by
    ext ⟨x1, x2⟩
    simp only [mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi1, hi2⟩, rfl⟩; exact ⟨x2, ⟨i, hi1, hi2⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨i, hi1, hi2⟩, rfl, rfl⟩; exact ⟨⟨i, hi1, hi2⟩, rfl⟩
  rw [this, card_image_of_injective _ (Prod.mk_right_injective a)]

/-- `ℓ_d`: the number of occupied lines in direction `d`, as the number of distinct
`projL d`-values of the rows. -/
theorem card_occ_dir {M n q : ℕ} (B : Fin M → Fin n → Fin q) (d : Fin n) :
    (univ.filter fun c : {i : Fin n // i ≠ d} → Fin q => 0 < occ B ⟨d, c⟩).card =
      (univ.image fun i => projL d (B i)).card := by
  classical
  congr 1; ext c
  simp only [mem_filter, mem_univ, true_and, mem_image, occ_pos_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, funext fun j => hi j⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, fun j => rfl⟩

theorem card_occ_eq_sum {M n q : ℕ} (B : Fin M → Fin n → Fin q) :
    (univ.filter fun g : Line n q => 0 < occ B g).card =
      ∑ d, (univ.image fun i => projL d (B i)).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← card_occ_dir, Finset.card_filter]

theorem sum_aF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n) :
    ∑ c, aF B ⟨o, c⟩ = (univ.image fun i => projL o.1.2 (B i)).card := by
  classical
  have hpq : o.1.1 ≠ o.1.2 := ne_of_lt o.2
  simp_rw [aF, faceRows_eq]
  rw [sum_card_image_fiber (fun i => projF o (B i)) (fun i => B i o.1.1)]
  let φ : ({i : Fin n // i ≠ o.1.2} → Fin q) →
      ({i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q) × Fin q :=
    fun c => (fun j => c ⟨j.1, j.2.2⟩, c ⟨o.1.1, hpq⟩)
  have hφ : Function.Injective φ := by
    intro c c' h
    simp only [φ, Prod.mk.injEq] at h
    funext j
    by_cases hj : j.1 = o.1.1
    · have : j = ⟨o.1.1, hpq⟩ := Subtype.ext hj
      rw [this]; exact h.2
    · exact congrFun h.1 ⟨j.1, hj, j.2⟩
  have : (univ.image fun i => (projF o (B i), B i o.1.1)) =
      (univ.image fun i => projL o.1.2 (B i)).image φ := by
    rw [Finset.image_image]; rfl
  rw [this, card_image_of_injective _ hφ]

theorem sum_bF {M n q : ℕ} (B : Fin M → Fin n → Fin q) (o : Orient n) :
    ∑ c, bF B ⟨o, c⟩ = (univ.image fun i => projL o.1.1 (B i)).card := by
  classical
  have hpq : o.1.2 ≠ o.1.1 := (ne_of_lt o.2).symm
  simp_rw [bF, faceRows_eq]
  rw [sum_card_image_fiber (fun i => projF o (B i)) (fun i => B i o.1.2)]
  let φ : ({i : Fin n // i ≠ o.1.1} → Fin q) →
      ({i : Fin n // i ≠ o.1.1 ∧ i ≠ o.1.2} → Fin q) × Fin q :=
    fun c => (fun j => c ⟨j.1, j.2.1⟩, c ⟨o.1.2, hpq⟩)
  have hφ : Function.Injective φ := by
    intro c c' h
    simp only [φ, Prod.mk.injEq] at h
    funext j
    by_cases hj : j.1 = o.1.2
    · have : j = ⟨o.1.2, hpq⟩ := Subtype.ext hj
      rw [this]; exact h.2
    · exact congrFun h.1 ⟨j.1, j.2, hj⟩
  have : (univ.image fun i => (projF o (B i), B i o.1.2)) =
      (univ.image fun i => projL o.1.1 (B i)).image φ := by
    rw [Finset.image_image]; rfl
  rw [this, card_image_of_injective _ hφ]

theorem sum_orient {n : ℕ} (f : Fin n → ℤ) :
    ∑ o : Orient n, (f o.1.1 + f o.1.2) = ((n : ℤ) - 1) * ∑ d, f d := by
  classical
  have hs : ∀ h : Fin n × Fin n → ℤ, ∑ o : Orient n, h o.1 =
      ∑ a, ∑ b, if a < b then h (a, b) else 0 := by
    intro h
    rw [← Finset.sum_subtype (univ.filter fun pr : Fin n × Fin n => pr.1 < pr.2)
      (by simp) h, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, hs (fun pr => f pr.1), hs (fun pr => f pr.2)]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  have : ∀ b, ((if a < b then f a else 0) + if b < a then f a else 0) =
      if b ≠ a then f a else 0 := by
    intro b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ne_of_gt h, not_lt.2 h.le]
    · simp [h]
    · simp [h, ne_of_lt h, not_lt.2 h.le]
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne', card_erase_of_mem (mem_univ _)]
  have hn : 1 ≤ n := a.pos
  simp [mul_comm, Nat.cast_sub hn]

theorem Lsum_nonneg {M n q : ℕ} (B : Fin M → Fin n → Fin q) : 0 ≤ Lsum B := by
  unfold Lsum
  refine Finset.sum_nonneg (fun g hg => ?_)
  simp only [mem_filter, mem_univ, true_and] at hg
  have : (1 : ℤ) ≤ occ B g := by exact_mod_cast hg
  linarith

theorem sum_face_filter {n q : ℕ} {β : Type*} [AddCommMonoid β] (f : Face n q → β) (o : Orient n) :
    ∑ F ∈ univ.filter (fun F : Face n q => F.1 = o), f F = ∑ c, f ⟨o, c⟩ := by
  classical
  rw [Finset.sum_filter, sum_face]
  rw [Fintype.sum_eq_single o (fun o' ho' => by simp [ho'])]
  simp

/-- `f(e) = s e − P(e)` grows by at least `min(z, s)^2` from `e` to `e + z`. -/
theorem fq_step (q : ℕ) (hq : 2 ≤ q) (e z : ℤ) (he : 0 ≤ e) (hz : 0 ≤ z) :
    (min z ((q : ℤ) - 1)) ^ 2 + (((q : ℤ) - 1) * e - Pfun q e) ≤
      ((q : ℤ) - 1) * (e + z) - Pfun q (e + z) := by
  have _ := he
  set s : ℤ := (q : ℤ) - 1 with hs
  have hs0 : 0 < s := by omega
  -- monotonicity of `f`
  have hmono : ∀ x y : ℤ, 0 ≤ x → x ≤ y → s * x - Pfun q x ≤ s * y - Pfun q y := by
    intro x y hx hxy
    refine mono_of_step (f := fun u => s * u - Pfun q u) (a := 0) (fun u _ => ?_) y x hx hxy
    have := pfun_succ_sub_le q hq u
    show s * u - Pfun q u ≤ s * (u + 1) - Pfun q (u + 1)
    nlinarith
  rcases le_or_gt s z with hzs | hzs
  · rw [min_eq_right hzs]
    have hP : Pfun q (e + s) = Pfun q e := by
      unfold Pfun; simp only; rw [← hs]; simp
    have := hmono (e + s) (e + z) (by linarith) (by linarith)
    rw [hP] at this
    nlinarith
  · rw [min_eq_left hzs.le]
    unfold Pfun; simp only; rw [← hs]
    have d1 := Int.mul_ediv_add_emod e s
    have d2 := Int.mul_ediv_add_emod (e + z) s
    have r1 := Int.emod_nonneg e hs0.ne'
    have r2 := Int.emod_lt_of_pos e hs0
    have r3 := Int.emod_nonneg (e + z) hs0.ne'
    have r4 := Int.emod_lt_of_pos (e + z) hs0
    set k := e / s
    set ρ := e % s
    set k' := (e + z) / s
    set ρ' := (e + z) % s
    have hk1 : k' - k < 2 := by
      by_contra h; push Not at h
      have : s * 2 ≤ s * (k' - k) := mul_le_mul_of_nonneg_left h hs0.le
      nlinarith
    have hk2 : 0 ≤ k' - k := by
      by_contra h; push Not at h
      have : s * (k' - k) ≤ s * (-1) := mul_le_mul_of_nonneg_left (by omega) hs0.le
      nlinarith
    rcases (show k' = k ∨ k' = k + 1 by omega) with h | h
    · rw [h] at d2
      have : ρ' = ρ + z := by linarith
      rw [this]; nlinarith
    · rw [h] at d2
      have : ρ' = ρ + z - s := by linarith
      rw [this]; nlinarith

/-! ### Glieder 4 to 8: hole bound (2) -/

/-- **Glied 4** (distinct rows). `ℓ = n M − L`, `∑_{w ∉ U} d(w) = q (n M − L) − n M`, and (3):
`H ≤ q^n − (1 + n s) M + q L + ∑_{w ∉ U} C(d(w), 2)`. -/
theorem glied4 {M n q : ℕ} (B : Fin M → Fin n → Fin q) (hB : Function.Injective B) :
    ((univ.filter fun g : Line n q => 0 < occ B g).card : ℤ) = (n : ℤ) * M - Lsum B ∧
      ∑ w ∈ (univ.image B)ᶜ, (deg B w : ℤ) =
        (q : ℤ) * ((n : ℤ) * M - Lsum B) - (n : ℤ) * M ∧
      ((holes B).card : ℤ) ≤ (q : ℤ) ^ n - (1 + (n : ℤ) * ((q : ℤ) - 1)) * M +
        (q : ℤ) * Lsum B + ∑ w ∈ (univ.image B)ᶜ, ((deg B w).choose 2 : ℤ) := by
  classical
  have hℓ := card_occ_lines B
  have hU : (univ.image B).card = M := by rw [card_image_of_injective _ hB]; simp
  -- sum of degrees over all words
  have hall : ∑ w, (deg B w : ℤ) = (q : ℤ) * ((n : ℤ) * M - Lsum B) := by
    rw [← hℓ]
    unfold deg
    simp_rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
    have : ∀ g : Line n q, ∑ w : Fin n → Fin q,
        (if OnLine g w ∧ 0 < occ B g then (1 : ℤ) else 0) =
        if 0 < occ B g then (q : ℤ) else 0 := by
      intro g
      by_cases h : 0 < occ B g
      · simp only [h, and_true, ite_true]
        rw [← Finset.sum_filter, Finset.sum_const, card_points_on_line]; simp
      · simp [h]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const]; simp [mul_comm]
  -- on the rows the degree is `n`
  have hrow : ∀ w ∈ univ.image B, deg B w = n := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    unfold deg
    refine Eq.trans ?_ (card_lines_through (q := q) (B i))
    congr 1; ext g
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact fun h => (occ_pos_iff B g).2 ⟨i, h⟩
  have hsumU : ∑ w ∈ univ.image B, (deg B w : ℤ) = (n : ℤ) * M := by
    rw [Finset.sum_congr rfl (fun w hw => by rw [hrow w hw]), Finset.sum_const, hU]; simp [mul_comm]
  have hdeg : ∑ w ∈ (univ.image B)ᶜ, (deg B w : ℤ) =
      (q : ℤ) * ((n : ℤ) * M - Lsum B) - (n : ℤ) * M := by
    rw [← hall, ← Finset.sum_compl_add_sum (univ.image B), hsumU]; ring
  refine ⟨hℓ, hdeg, ?_⟩
  -- holes
  have hH : holes B = (univ.image B)ᶜ.filter (fun w => deg B w = 0) := by
    ext w; rw [mem_holes_iff]; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ.image B)ᶜ)
    (fun w => deg B w = 0)
  rw [← hH, card_compl, hU] at hsplit
  have hcard : Fintype.card (Fin n → Fin q) = q ^ n := by simp
  rw [hcard] at hsplit
  have hpos : (((univ.image B)ᶜ.filter fun w => ¬ deg B w = 0).card : ℤ) =
      ∑ w ∈ (univ.image B)ᶜ, (if 0 < deg B w then (1 : ℤ) else 0) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : deg B w = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  have hle : ∑ w ∈ (univ.image B)ᶜ, (deg B w : ℤ) ≤
      ∑ w ∈ (univ.image B)ᶜ, (if 0 < deg B w then (1 : ℤ) else 0) +
        ∑ w ∈ (univ.image B)ᶜ, ((deg B w).choose 2 : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun w _ => le_ite_add_choose_two _)
  have hM : M ≤ q ^ n := by
    have := card_le_univ (univ.image B); rw [hU, hcard] at this; exact this
  have hsplitZ : ((holes B).card : ℤ) + (((univ.image B)ᶜ.filter fun w => ¬ deg B w = 0).card : ℤ)
      = (q : ℤ) ^ n - M := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsplit
    push_cast [hM] at this; linarith
  rw [hpos] at hsplitZ
  rw [hdeg] at hle
  nlinarith

/-- **Glied 5** (distinct rows, strength `n − 2`). Every face is occupied, and
`∑_{w ∉ U} C(d(w), 2) = ∑_F (a_F b_F − m_F)`. -/
theorem glied5 {M n q : ℕ} (B : Fin M → Fin n → Fin q) (hB : Function.Injective B)
    (hCA : IsCoveringArray M (n - 2) n q B) :
    (∀ F : Face n q, 1 ≤ mF B F) ∧
      ∑ w ∈ (univ.image B)ᶜ, ((deg B w).choose 2 : ℤ) =
        ∑ F : Face n q, ((aF B F : ℤ) * bF B F - mF B F) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨o, c⟩
    let T : Finset (Fin n) := univ.filter fun i => i ≠ o.1.1 ∧ i ≠ o.1.2
    have hT : T.card = n - 2 := by
      rw [← card_face_index o, Fintype.card_subtype]
    obtain ⟨i, hi⟩ := hCA T hT (fun j => c ⟨j.1, (mem_filter.1 j.2).2⟩)
    unfold mF
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨i, ?_⟩
    simp only [faceRows, mem_filter, mem_univ, true_and]
    intro j
    exact hi ⟨j.1, mem_filter.2 ⟨mem_univ _, j.2⟩⟩
  · have hU : (univ.image B).card = M := by rw [card_image_of_injective _ hB]; simp
    -- `C(d(w), 2)` as a count of orientations
    have h1 : ∀ w, ((deg B w).choose 2 : ℤ) =
        ∑ o : Orient n, (if lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w then (1 : ℤ) else 0) := by
      intro w
      rw [deg_eq_card, choose_two_card, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun o _ => ?_)
      simp
    simp_rw [h1]
    rw [Finset.sum_comm, sum_face]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib, ← card_both B o]
    have hsum : (∑ c, (mF B ⟨o, c⟩ : ℤ)) = M := by exact_mod_cast sum_mF B o
    rw [hsum]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin q)))
      (fun w => w ∈ univ.image B)
    have hrows : ((univ.filter fun w : Fin n → Fin q =>
        lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w).filter (fun w => w ∈ univ.image B)) = univ.image B := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_image, and_iff_right_iff_imp]
      rintro ⟨i, rfl⟩
      exact ⟨(lineOcc_iff B _ _).2 ⟨i, fun _ _ => rfl⟩, (lineOcc_iff B _ _).2 ⟨i, fun _ _ => rfl⟩⟩
    have h2 := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun w : Fin n → Fin q => lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w)
      (fun w => w ∈ univ.image B)
    rw [hrows, hU] at h2
    have h3 : ((univ.image B)ᶜ.filter fun w => lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w) =
        (univ.filter fun w : Fin n → Fin q =>
          lineOcc B o.1.1 w ∧ lineOcc B o.1.2 w).filter (fun w => w ∉ univ.image B) := by
      ext w; simp only [mem_filter, mem_compl, mem_univ, true_and]; tauto
    rw [h3]
    clear hsplit
    omega

/-- **Glied 6** (distinct rows, strength `n − 2`, `n − 1 ≥ q`).
`∑_F (2 m_F − a_F − b_F) = (n − 1) L ≥ q L`, and (4):
`H ≤ q^n − (1 + n s) M + ∑_F [(a_F − 1)(b_F − 1) + m_F − 1]`. -/
theorem glied6 {M n q : ℕ} (B : Fin M → Fin n → Fin q) (hB : Function.Injective B)
    (hCA : IsCoveringArray M (n - 2) n q B) (hqn : q + 1 ≤ n) :
    ∑ F : Face n q, (2 * (mF B F : ℤ) - aF B F - bF B F) = ((n : ℤ) - 1) * Lsum B ∧
      (q : ℤ) * Lsum B ≤ ((n : ℤ) - 1) * Lsum B ∧
      ((holes B).card : ℤ) ≤ (q : ℤ) ^ n - (1 + (n : ℤ) * ((q : ℤ) - 1)) * M +
        ∑ F : Face n q, (((aF B F : ℤ) - 1) * ((bF B F : ℤ) - 1) + mF B F - 1) := by
  classical
  have hL0 := Lsum_nonneg B
  have part1 : ∑ F : Face n q, (2 * (mF B F : ℤ) - aF B F - bF B F) = ((n : ℤ) - 1) * Lsum B := by
    rw [sum_face]
    have : ∀ o : Orient n, ∑ c, (2 * (mF B ⟨o, c⟩ : ℤ) - aF B ⟨o, c⟩ - bF B ⟨o, c⟩) =
        2 * (M : ℤ) - ((univ.image fun i => projL o.1.1 (B i)).card +
          (univ.image fun i => projL o.1.2 (B i)).card : ℤ) := by
      intro o
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (∑ c, (mF B ⟨o, c⟩ : ℤ)) = M := by exact_mod_cast sum_mF B o
      have h2 : (∑ c, (aF B ⟨o, c⟩ : ℤ)) = (univ.image fun i => projL o.1.2 (B i)).card := by
        exact_mod_cast sum_aF B o
      have h3 : (∑ c, (bF B ⟨o, c⟩ : ℤ)) = (univ.image fun i => projL o.1.1 (B i)).card := by
        exact_mod_cast sum_bF B o
      rw [h1, h2, h3]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib,
      sum_orient (fun d => ((univ.image fun i => projL d (B i)).card : ℤ))]
    simp only [Finset.sum_const, Finset.card_univ, card_orient, nsmul_eq_mul]
    have hℓ := card_occ_lines B
    rw [card_occ_eq_sum] at hℓ
    push_cast at hℓ
    rw [hℓ]
    have hJ := choose_two_mul_two n
    linear_combination (M : ℤ) * hJ
  have part2 : (q : ℤ) * Lsum B ≤ ((n : ℤ) - 1) * Lsum B := by
    have : (q : ℤ) ≤ (n : ℤ) - 1 := by
      have : ((q + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hqn
      push_cast at this; linarith
    exact mul_le_mul_of_nonneg_right this hL0
  refine ⟨part1, part2, ?_⟩
  obtain ⟨-, -, h4⟩ := glied4 B hB
  obtain ⟨-, h5⟩ := glied5 B hB hCA
  have : ∑ F : Face n q, (((aF B F : ℤ) - 1) * ((bF B F : ℤ) - 1) + mF B F - 1) =
      ∑ F : Face n q, (2 * (mF B F : ℤ) - aF B F - bF B F) +
        ∑ F : Face n q, ((aF B F : ℤ) * bF B F - mF B F) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun F _ => by ring)
  rw [this, part1, ← h5]
  linarith

/-- **Glied 7**, first two parts (strength `n − 2`). For a fixed orientation `o`:
`∑_{F of o} z_F = e` with `z_F = m_F − 1`, `e = M − q^(n−2)`, and
`(a_F − 1)(b_F − 1) ≤ min(z_F, s)^2` for every face. -/
theorem glied7_faces {M n q : ℕ} (B : Fin M → Fin n → Fin q)
    (hCA : IsCoveringArray M (n - 2) n q B) (o : Orient n) :
    ∑ F ∈ univ.filter (fun F : Face n q => F.1 = o), ((mF B F : ℤ) - 1) =
        (M : ℤ) - (q : ℤ) ^ (n - 2) ∧
      ∀ F : Face n q, ((aF B F : ℤ) - 1) * ((bF B F : ℤ) - 1) ≤
        (min ((mF B F : ℤ) - 1) ((q : ℤ) - 1)) ^ 2 := by
  classical
  have _ := hCA
  refine ⟨?_, ?_⟩
  · rw [sum_face_filter (fun F => ((mF B F : ℤ) - 1)) o, Finset.sum_sub_distrib]
    have h1 : (∑ c, (mF B ⟨o, c⟩ : ℤ)) = M := by exact_mod_cast sum_mF B o
    rw [h1]
    simp [card_face_index]
  · intro F
    have ham : aF B F ≤ mF B F := card_image_le
    have hbm : bF B F ≤ mF B F := card_image_le
    have haq : aF B F ≤ q := by
      have := card_le_univ ((faceRows B F).image fun i => B i F.1.1.1)
      rw [Fintype.card_fin] at this; exact this
    have hbq : bF B F ≤ q := by
      have := card_le_univ ((faceRows B F).image fun i => B i F.1.1.2)
      rw [Fintype.card_fin] at this; exact this
    rcases Nat.eq_zero_or_pos (mF B F) with hm | hm
    · have ha : aF B F = 0 := by omega
      have hb : bF B F = 0 := by omega
      rw [ha, hb, hm]
      have : (0 : ℤ) ≤ (q : ℤ) := by positivity
      push_cast
      rw [min_eq_left (by linarith)]; norm_num
    · have ha : 1 ≤ aF B F := by
        unfold aF; rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, image_nonempty]
        unfold mF at hm; exact card_pos.1 hm
      have hb : 1 ≤ bF B F := by
        unfold bF; rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, image_nonempty]
        unfold mF at hm; exact card_pos.1 hm
      set k := min ((mF B F : ℤ) - 1) ((q : ℤ) - 1)
      have hka : (aF B F : ℤ) - 1 ≤ k := le_min (by omega) (by omega)
      have hkb : (bF B F : ℤ) - 1 ≤ k := le_min (by omega) (by omega)
      have ha0 : (0 : ℤ) ≤ (aF B F : ℤ) - 1 := by omega
      have hb0 : (0 : ℤ) ≤ (bF B F : ℤ) - 1 := by omega
      rw [sq]
      exact mul_le_mul hka hkb hb0 (ha0.trans hka)

/-- **Glied 7**, third part (pure arithmetic). For natural numbers `z_i` with sum `e` and
`s = q − 1 ≥ 1`: `∑ min(z_i, s)^2 ≤ s e − P(e)`. -/
theorem glied7_sq {ι : Type*} (q : ℕ) (hq : 2 ≤ q) (S : Finset ι) (z : ι → ℕ) :
    ∑ i ∈ S, (min (z i : ℤ) ((q : ℤ) - 1)) ^ 2 ≤
      ((q : ℤ) - 1) * (∑ i ∈ S, (z i : ℤ)) - Pfun q (∑ i ∈ S, (z i : ℤ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Pfun]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : (0 : ℤ) ≤ ∑ i ∈ S, (z i : ℤ) := Finset.sum_nonneg (fun i _ => by positivity)
    have := fq_step q hq (∑ i ∈ S, (z i : ℤ)) (z a) h0 (by positivity)
    rw [add_comm (z a : ℤ)]
    linarith

/-- Glied 8 for distinct rows (first sentence of the Begründung of Glied 8). -/
theorem glied8_inj {M n q : ℕ} (B : Fin M → Fin n → Fin q) (hB : Function.Injective B)
    (hCA : IsCoveringArray M (n - 2) n q B) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) :
    ((holes B).card : ℤ) ≤ holeRhs n q ((M : ℤ) - (q : ℤ) ^ (n - 2)) := by
  classical
  obtain ⟨-, -, h6⟩ := glied6 B hB hCA hqn
  obtain ⟨hm1, -⟩ := glied5 B hB hCA
  set e : ℤ := (M : ℤ) - (q : ℤ) ^ (n - 2) with he
  have hor : ∀ o : Orient n,
      ∑ c, (((aF B ⟨o, c⟩ : ℤ) - 1) * ((bF B ⟨o, c⟩ : ℤ) - 1) + mF B ⟨o, c⟩ - 1) ≤
        (q : ℤ) * e - Pfun q e := by
    intro o
    obtain ⟨hsum, hab⟩ := glied7_faces B hCA o
    rw [sum_face_filter (fun F => ((mF B F : ℤ) - 1)) o] at hsum
    have hz : ∀ c, (((mF B ⟨o, c⟩ - 1 : ℕ)) : ℤ) = (mF B ⟨o, c⟩ : ℤ) - 1 := by
      intro c; have := hm1 ⟨o, c⟩; push_cast [this]; ring
    have hsq := glied7_sq q hq univ (fun c => mF B ⟨o, c⟩ - 1)
    simp_rw [hz] at hsq
    rw [hsum] at hsq
    have : ∑ c, (((aF B ⟨o, c⟩ : ℤ) - 1) * ((bF B ⟨o, c⟩ : ℤ) - 1)) ≤
        ∑ c, (min ((mF B ⟨o, c⟩ : ℤ) - 1) ((q : ℤ) - 1)) ^ 2 :=
      Finset.sum_le_sum (fun c _ => hab ⟨o, c⟩)
    have hsplit : ∑ c, (((aF B ⟨o, c⟩ : ℤ) - 1) * ((bF B ⟨o, c⟩ : ℤ) - 1) + mF B ⟨o, c⟩ - 1) =
        ∑ c, (((aF B ⟨o, c⟩ : ℤ) - 1) * ((bF B ⟨o, c⟩ : ℤ) - 1)) + ∑ c, ((mF B ⟨o, c⟩ : ℤ) - 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun c _ => by ring)
    rw [hsplit, hsum]
    linarith
  rw [sum_face] at h6
  have hsumo := Finset.sum_le_sum (s := (univ : Finset (Orient n))) (fun o _ => hor o)
  rw [Finset.sum_const, Finset.card_univ, card_orient, nsmul_eq_mul] at hsumo
  unfold holeRhs
  simp only
  have hM : (q : ℤ) ^ (n - 2) + e = M := by rw [he]; ring
  rw [hM]
  linarith

/-- **Glied 8**, hole bound (2). For every `CA(M; n − 2, n, q)` (repeated rows allowed) with
`n − 1 ≥ q ≥ 2`: `H ≤ q^n − (1 + n s) M + J (q e − P(e))`, `e = M − q^(n−2)`. -/
theorem glied8 {M n q : ℕ} (B : Fin M → Fin n → Fin q) (hCA : IsCoveringArray M (n - 2) n q B)
    (hq : 2 ≤ q) (hqn : q + 1 ≤ n) :
    ((holes B).card : ℤ) ≤ holeRhs n q ((M : ℤ) - (q : ℤ) ^ (n - 2)) := by
  obtain ⟨M', B', hinj, hrange, hle, hCA'⟩ := glied3_dedup B hCA
  rw [← glied3_holes B B' hrange]
  have h1 := glied8_inj B' hinj hCA' hq hqn
  obtain ⟨T, -, hT⟩ := (univ : Finset (Fin n)).exists_subset_card_eq (n := n - 2) (by simp)
  have hM' := (glied1 B' hCA' T hT).2.2.2
  refine h1.trans (glied3_holeRhs n q hq hqn _ _ ?_ ?_)
  · have : ((q ^ (n - 2) : ℕ) : ℤ) ≤ M' := by exact_mod_cast hM'
    push_cast at this; linarith
  · have : (M' : ℤ) ≤ M := by exact_mod_cast hle
    linarith

/-! ### Glieder 9 to 11: symbol cut -/

/-- The frequency of the symbol `α` in column `c`. -/
def symCount {N k q : ℕ} (A : Fin N → Fin k → Fin q) (c : Fin k) (α : Fin q) : ℕ :=
  (univ.filter fun i => A i c = α).card

/-- The row indices of the symbol cut: rows with entry `α` in column `c` (Glied 9). -/
def cutRows {N k q : ℕ} (A : Fin N → Fin k → Fin q) (c : Fin k) (α : Fin q) : Finset (Fin N) :=
  univ.filter fun i => A i c = α

/-- The symbol cut (Glied 9): the rows with entry `α` in column `c`, in their original order,
with column `c` deleted. The remaining columns `R` are numbered by `c.succAbove`. -/
noncomputable def cut {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q) (c : Fin (t + 2)) (α : Fin q) :
    Fin (cutRows A c α).card → Fin (t + 1) → Fin q :=
  fun j col => A ((cutRows A c α).orderEmbOfFin rfl j) (c.succAbove col)

/-! ### Helper lemmas for Glieder 9 to 11 (round 11) -/

theorem cutRows_iff {N k q : ℕ} (A : Fin N → Fin k → Fin q) (c : Fin k) (α : Fin q) (i : Fin N) :
    i ∈ cutRows A c α ↔ A i c = α := by simp [cutRows]

/-- The rows of the cut are exactly the rows `i` of `A` with `A i c = α`, read off `c`. -/
theorem exists_cut_index {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q) (c : Fin (t + 2))
    (α : Fin q) (i : Fin N) (hi : A i c = α) :
    ∃ j, (cutRows A c α).orderEmbOfFin rfl j = i := by
  have : i ∈ Set.range ((cutRows A c α).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; simpa [cutRows] using hi
  exact this

theorem cut_apply {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q) (c : Fin (t + 2)) (α : Fin q)
    (j : Fin (cutRows A c α).card) (col : Fin (t + 1)) :
    cut A c α j col = A ((cutRows A c α).orderEmbOfFin rfl j) (c.succAbove col) := rfl

/-- Words that agree off position `j` are at Hamming distance at most one, and conversely. -/
theorem dist_le_one_iff {n q : ℕ} (v w : Fin (n + 1) → Fin q) :
    hammingDist v w ≤ 1 ↔ ∃ j, ∀ k, k ≠ j → v k = w k := by
  classical
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · rw [hammingDist_eq_zero] at h0; exact ⟨0, fun k _ => by rw [h0]⟩
    · unfold hammingDist at h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      refine ⟨p, fun k hk => ?_⟩
      by_contra hne
      have : k ∈ univ.filter fun k => v k ≠ w k := by simp [hne]
      rw [hp, mem_singleton] at this; exact hk this
  · rintro ⟨j, hj⟩
    unfold hammingDist
    calc (univ.filter fun k => v k ≠ w k).card ≤ ({j} : Finset (Fin (n + 1))).card := by
          apply card_le_card; intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk
          simp only [mem_singleton]; by_contra h; exact hk (hj k h)
      _ = 1 := card_singleton _

theorem mem_holes_cut {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q) (c : Fin (t + 2)) (α : Fin q)
    (w : Fin (t + 1) → Fin q) :
    w ∈ holes (cut A c α) ↔
      ∀ s ∈ cutRows A c α, 1 < hammingDist w (fun k => A s (c.succAbove k)) := by
  simp only [holes, mem_filter, mem_univ, true_and]
  constructor
  · intro h s hs
    obtain ⟨j, hj⟩ := exists_cut_index A c α s ((cutRows_iff A c α s).1 hs)
    have := h j; rw [show cut A c α j = fun k => A s (c.succAbove k) by
      funext k; rw [cut_apply, hj]] at this; exact this
  · intro h j
    exact h _ (orderEmbOfFin_mem (cutRows A c α) rfl j)

/-- The `t`-set of columns `T_j = {c, c.succAbove j}ᶜ`. -/
def Tj {t : ℕ} (c : Fin (t + 2)) (j : Fin (t + 1)) : Finset (Fin (t + 2)) :=
  (univ.erase c).erase (c.succAbove j)

theorem card_Tj {t : ℕ} (c : Fin (t + 2)) (j : Fin (t + 1)) : (Tj c j).card = t := by
  unfold Tj
  rw [card_erase_of_mem (by simp [Fin.succAbove_ne]), card_erase_of_mem (mem_univ _)]
  simp

theorem agree_iff {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q) (c : Fin (t + 2))
    (j : Fin (t + 1)) (i s : Fin N) :
    (∀ k, k ≠ j → A i (c.succAbove k) = A s (c.succAbove k)) ↔
      (fun x : Tj c j => A i x) = (fun x : Tj c j => A s x) := by
  constructor
  · intro h; funext x
    have hx := x.2
    simp only [Tj, mem_erase, mem_univ, and_true] at hx
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx.2
    rw [← hk]; apply h; rintro rfl; exact hx.1 hk.symm
  · intro h k hk
    have hx : c.succAbove k ∈ Tj c j := by
      simp only [Tj, mem_erase, mem_univ, and_true]
      exact ⟨fun h' => hk (Fin.succAbove_right_injective h'), Fin.succAbove_ne c k⟩
    exact congrFun h ⟨_, hx⟩

/-- Counting lemma behind Glied 10: if every index of `X` has a partner outside `X` with the same
`T_j`-tuple, then `|X| ≤ N − q^t`. -/
theorem card_charged {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q)
    (hA : IsCoveringArray N t (t + 2) q A) (c : Fin (t + 2)) (j : Fin (t + 1)) (X : Finset (Fin N))
    (hX : ∀ i ∈ X, ∃ i' ∉ X, (fun x : Tj c j => A i' x) = (fun x : Tj c j => A i x)) :
    X.card + q ^ t ≤ N := by
  classical
  let f : Fin N → (Tj c j → Fin q) := fun i x => A i x
  have himg : univ.image f = Xᶜ.image f := by
    apply le_antisymm
    · intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      by_cases hi : i ∈ X
      · obtain ⟨i', hi', he⟩ := hX i hi
        exact mem_image.2 ⟨i', by simpa using hi', he⟩
      · exact mem_image.2 ⟨i, by simpa using hi, rfl⟩
    · exact image_subset_image (subset_univ _)
  have hsurj : univ.image f = univ := by
    apply eq_univ_of_forall; intro u
    obtain ⟨i, hi⟩ := hA (Tj c j) (card_Tj c j) u
    exact mem_image.2 ⟨i, mem_univ _, funext hi⟩
  have h1 : (univ.image f).card = q ^ t := by
    rw [hsurj, card_univ, Fintype.card_fun, Fintype.card_coe, card_Tj, Fintype.card_fin]
  have h2 : (Xᶜ.image f).card ≤ N - X.card := by
    refine (card_image_le).trans ?_
    rw [card_compl, Fintype.card_fin]
  have hXN : X.card ≤ N := by simpa using card_le_univ X
  have h3 : (univ.image f).card = (Xᶜ.image f).card := by rw [himg]
  omega

theorem gfun_mono (n q : ℕ) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) (u v : ℤ) (hu : 0 ≤ u) (huv : u ≤ v) :
    Gfun n q u ≤ Gfun n q v := by
  refine mono_of_step (f := Gfun n q) (a := 0) (fun y hy => ?_) v u hu huv
  obtain ⟨h1, h2⟩ := glied2_step n q hq hqn y hy
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith

/-- **Glied 9.** For a `CA(N; t, t + 2, q)` with `t ≥ 1`, any column `c` and any symbol `α`, the
cut is a `CA(M; t − 1, t + 1, q)` with `M ≥ q^(t−1)`. If `α` has least frequency in `c`, then
`e = M − q^(t−1) ≤ ⌊x / q⌋`. -/
theorem glied9 {N t q : ℕ} (ht : 1 ≤ t) (A : Fin N → Fin (t + 2) → Fin q)
    (hA : IsCoveringArray N t (t + 2) q A) (c : Fin (t + 2)) (α : Fin q) :
    IsCoveringArray (cutRows A c α).card (t - 1) (t + 1) q (cut A c α) ∧
      q ^ (t - 1) ≤ (cutRows A c α).card ∧
      ((∀ β : Fin q, symCount A c α ≤ symCount A c β) →
        ((cutRows A c α).card : ℤ) - (q : ℤ) ^ (t - 1) ≤ ((N : ℤ) - (q : ℤ) ^ t) / (q : ℤ)) := by
  classical
  have hcut : IsCoveringArray (cutRows A c α).card (t - 1) (t + 1) q (cut A c α) := by
    intro T' hT' u
    let T : Finset (Fin (t + 2)) := insert c (T'.map ⟨c.succAbove, Fin.succAbove_right_injective⟩)
    have hcT : c ∉ T'.map ⟨c.succAbove, Fin.succAbove_right_injective⟩ := by
      simp [Fin.succAbove_ne]
    have hT : T.card = t := by
      rw [card_insert_of_notMem hcT, card_map, hT']; omega
    let u' : T → Fin q := fun x =>
      if h : ∃ y ∈ T', c.succAbove y = x.1 then u ⟨h.choose, h.choose_spec.1⟩ else α
    obtain ⟨i, hi⟩ := hA T hT u'
    have hic : A i c = α := by
      have := hi ⟨c, mem_insert_self _ _⟩
      have hn : ¬ ∃ y ∈ T', c.succAbove y = c := by
        rintro ⟨y, -, hy⟩; exact Fin.succAbove_ne c y hy
      rw [this]; simp only [u']; exact dite_eq_right hn
    obtain ⟨j, hj⟩ := exists_cut_index A c α i hic
    refine ⟨j, fun y => ?_⟩
    rw [cut_apply, hj]
    have hyT : c.succAbove y.1 ∈ T := mem_insert_of_mem (mem_map_of_mem _ y.2)
    rw [hi ⟨_, hyT⟩]
    simp only [u']
    have hex : ∃ y' ∈ T', c.succAbove y' = c.succAbove y.1 := ⟨y.1, y.2, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    exact Subtype.ext (Fin.succAbove_right_injective hex.choose_spec.2)
  have hM : q ^ (t - 1) ≤ (cutRows A c α).card := by
    obtain ⟨T, -, hT⟩ := (univ : Finset (Fin (t + 1))).exists_subset_card_eq (n := t - 1) (by simp; omega)
    exact (glied1 (cut A c α) hcut T hT).2.2.2
  refine ⟨hcut, hM, fun hmin => ?_⟩
  have hsum : ∑ β : Fin q, symCount A c β = N := by
    unfold symCount
    rw [← card_eq_sum_card_fiberwise (f := fun i => A i c) (by intro i _; simp)]
    simp
  have hqM : q * (cutRows A c α).card ≤ N := by
    refine le_of_le_of_eq ?_ hsum
    have : ∑ _β : Fin q, symCount A c α ≤ ∑ β : Fin q, symCount A c β :=
      Finset.sum_le_sum (fun β _ => hmin β)
    simpa [symCount, cutRows, mul_comm] using this
  have hq0 : 0 < q := Fin.pos α
  rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hq0)]
  have hpow : (q : ℤ) ^ t = (q : ℤ) ^ (t - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  have : ((q * (cutRows A c α).card : ℕ) : ℤ) ≤ N := by exact_mod_cast hqM
  push_cast at this
  rw [hpow]; nlinarith

/-- **Glied 10**, inequality (S). For a `CA(N; t, t + 2, q)`, any column `c` and any symbol `α`:
`N − M − H ≤ n x` with `n = t + 1`, `M` the size and `H` the number of holes of the cut. -/
theorem glied10 {N t q : ℕ} (A : Fin N → Fin (t + 2) → Fin q)
    (hA : IsCoveringArray N t (t + 2) q A) (c : Fin (t + 2)) (α : Fin q) :
    (N : ℤ) - (cutRows A c α).card - (holes (cut A c α)).card ≤
      ((t : ℤ) + 1) * ((N : ℤ) - (q : ℤ) ^ t) := by
  classical
  set S := cutRows A c α with hS
  let r : Fin N → Fin (t + 1) → Fin q := fun i k => A i (c.succAbove k)
  let j0 : Fin (t + 1) := 0
  let H := holes (cut A c α)
  have hHr : ∀ i, r i ∈ H ↔ ∀ s ∈ S, 1 < hammingDist (r i) (r s) := fun i => mem_holes_cut A c α (r i)
  -- charged indices for each projection
  let X : Fin (t + 1) → Finset (Fin N) := fun j => Sᶜ.filter fun i =>
    (∃ s ∈ S, ∀ k, k ≠ j → r i k = r s k) ∨
      (j = j0 ∧ r i ∈ H ∧ ∃ i' ∈ Sᶜ, i' < i ∧ r i' = r i)
  let Y : Finset (Fin N) := Sᶜ.filter fun i => r i ∈ H ∧ ∀ i' ∈ Sᶜ, r i' = r i → i ≤ i'
  -- a hole word agrees with no cut row off any position
  have hnoagree : ∀ i, r i ∈ H → ∀ j, ∀ s ∈ S, ¬ ∀ k, k ≠ j → r i k = r s k := by
    intro i hi j s hs hag
    have := (hHr i).1 hi s hs
    have := (dist_le_one_iff (r i) (r s)).2 ⟨j, hag⟩
    omega
  have hXcard : ∀ j, (X j).card + q ^ t ≤ N := by
    intro j
    refine card_charged A hA c j (X j) (fun i hi => ?_)
    simp only [X, mem_filter, mem_compl] at hi
    obtain ⟨hiS, hcase⟩ := hi
    rcases hcase with ⟨s, hs, hag⟩ | ⟨hj, hH, i', hi'S, -, hr⟩
    · refine ⟨s, ?_, ((agree_iff A c j i s).1 hag).symm⟩
      simp only [X, mem_filter, mem_compl, not_and]; intro h; exact absurd hs h
    · -- the least index outside the cut with the same rest word
      have hne : (Sᶜ.filter fun i' => r i' = r i).Nonempty := ⟨i', by simp [hi'S, hr]⟩
      set i0 := (Sᶜ.filter fun i' => r i' = r i).min' hne
      have hi0 := min'_mem _ hne
      simp only [mem_filter, mem_compl] at hi0
      refine ⟨i0, ?_, (agree_iff A c j i0 i).1 (fun k _ => by
        have := congrFun hi0.2 k; exact this)⟩
      intro h
      rw [mem_filter] at h
      rcases h.2 with ⟨s, hs, hag⟩ | ⟨-, -, i'', hi''S, hlt, hr''⟩
      · exact hnoagree i0 (hi0.2 ▸ hH) j s hs hag
      · have : i0 ≤ i'' := min'_le _ _ (by
          simp only [mem_filter]; exact ⟨hi''S, hr''.trans hi0.2⟩)
        exact absurd hlt (not_lt.2 this)
  have hYcard : Y.card ≤ H.card := by
    refine card_le_card_of_injOn r (fun i hi => ?_) (fun i hi i' hi' he => ?_)
    · simp only [Y, coe_filter, Set.mem_ofPred_eq] at hi; exact hi.2.1
    · simp only [Y, coe_filter, Set.mem_ofPred_eq, mem_compl] at hi hi'
      exact le_antisymm (hi.2.2 i' (by simpa using hi'.1) he.symm) (hi'.2.2 i (by simpa using hi.1) he)
  have hcover : Sᶜ ⊆ (univ.biUnion X) ∪ Y := by
    intro i hi
    have hiS : i ∉ S := by simpa using hi
    by_cases hag : ∃ j, ∃ s ∈ S, ∀ k, k ≠ j → r i k = r s k
    · obtain ⟨j, hj⟩ := hag
      exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_compl.2 hiS, Or.inl hj⟩⟩)
    · push Not at hag
      have hH : r i ∈ H := by
        rw [hHr]; intro s hs
        by_contra hle; push Not at hle
        obtain ⟨j, hj⟩ := (dist_le_one_iff (r i) (r s)).1 hle
        obtain ⟨k, hk, hne⟩ := hag j s hs
        exact hne (hj k hk)
      by_cases hmin : ∃ i' ∈ Sᶜ, i' < i ∧ r i' = r i
      · exact mem_union_left _ (mem_biUnion.2 ⟨j0, mem_univ _, mem_filter.2 ⟨mem_compl.2 hiS, Or.inr ⟨rfl, hH, hmin⟩⟩⟩)
      · push Not at hmin
        refine mem_union_right _ ?_
        simp only [Y, mem_filter, mem_compl]
        exact ⟨hiS, hH, fun i' hi' he => not_lt.1 (fun h => hmin i' (mem_compl.2 hi') h he)⟩
  have hc := card_le_card hcover
  have hc1 := card_union_le (univ.biUnion X) Y
  have hc2 := card_biUnion_le (s := (univ : Finset (Fin (t + 1)))) (t := X)
  have hsum : ∑ j, (X j).card ≤ (t + 1) * (N - q ^ t) := by
    have : ∀ j ∈ (univ : Finset (Fin (t + 1))), (X j).card ≤ N - q ^ t := by
      intro j _; have := hXcard j; omega
    have := Finset.sum_le_sum this
    simpa [mul_comm] using this
  have hSc : Sᶜ.card = N - S.card := by rw [card_compl, Fintype.card_fin]
  have hSN : S.card ≤ N := by simpa using card_le_univ S
  have hqN : q ^ t ≤ N := by have := hXcard j0; omega
  have : (N - S.card : ℕ) ≤ (t + 1) * (N - q ^ t) + H.card := by omega
  have h' : ((N - S.card : ℕ) : ℤ) ≤ (((t + 1) * (N - q ^ t) + H.card : ℕ) : ℤ) := by
    exact_mod_cast this
  push_cast [hSN, hqN] at h'
  linarith

/-- **Glied 11**, first part: `t x + G(e) ≥ D / q` for the actual excess `e` of the cut
(written as `D ≤ q (t x + G(e))`). -/
theorem glied11_e {N t q : ℕ} (hq : 2 ≤ q) (hqt : q ≤ t) (A : Fin N → Fin (t + 2) → Fin q)
    (hA : IsCoveringArray N t (t + 2) q A) (c : Fin (t + 2)) (α : Fin q) :
    dB2 t q ≤ (q : ℤ) * ((t : ℤ) * ((N : ℤ) - (q : ℤ) ^ t) +
      Gfun (t + 1) q (((cutRows A c α).card : ℤ) - (q : ℤ) ^ (t - 1))) := by
  have ht : 1 ≤ t := by omega
  obtain ⟨hcut, -, -⟩ := glied9 ht A hA c α
  have hS := glied10 A hA c α
  have hcut' : IsCoveringArray (cutRows A c α).card (t + 1 - 2) (t + 1) q (cut A c α) := by
    rw [show t + 1 - 2 = t - 1 by omega]; exact hcut
  have hH := glied8 (cut A c α) hcut' hq (by omega)
  rw [show t + 1 - 2 = t - 1 by omega] at hH
  set M : ℤ := ((cutRows A c α).card : ℤ)
  set P : ℤ := (q : ℤ) ^ (t - 1) with hP
  have hpt : (q : ℤ) ^ t = q * P := by rw [hP, ← pow_succ']; congr 1; omega
  have hpt1 : (q : ℤ) ^ (t + 1) = q * (q * P) := by rw [pow_succ, hpt]; ring
  rw [holeRhs_eq] at hH
  rw [show t + 1 - 2 = t - 1 by omega] at hH
  rw [← hP, hpt1] at hH
  unfold dB2
  rw [hpt]
  have key : (q : ℤ) * P + ((t : ℤ) + 1) * ((q : ℤ) - 1) * P - q * (q * P) ≤
      (t : ℤ) * ((N : ℤ) - q * P) + Gfun (t + 1) q (M - P) := by
    push_cast at hH ⊢
    rw [hpt] at hS
    linarith
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have := mul_le_mul_of_nonneg_left key hq0
  nlinarith

/-- **Glied 11**, second part: with `α` of least frequency, `t x + G(y) ≥ D / q`, i.e. (1). -/
theorem glied11_y {N t q : ℕ} (hq : 2 ≤ q) (hqt : q ≤ t) (A : Fin N → Fin (t + 2) → Fin q)
    (hA : IsCoveringArray N t (t + 2) q A) (c : Fin (t + 2)) (α : Fin q)
    (hmin : ∀ β : Fin q, symCount A c α ≤ symCount A c β) :
    dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) := by
  have ht : 1 ≤ t := by omega
  obtain ⟨-, hM, he⟩ := glied9 ht A hA c α
  have he := he hmin
  have h0 : (0 : ℤ) ≤ ((cutRows A c α).card : ℤ) - (q : ℤ) ^ (t - 1) := by
    have : ((q ^ (t - 1) : ℕ) : ℤ) ≤ (cutRows A c α).card := by exact_mod_cast hM
    push_cast at this; linarith
  have hG := gfun_mono (t + 1) q hq (by omega) _ _ h0 he
  have h1 := glied11_e hq hqt A hA c α
  rw [lhsB2_eq]
  have hq0 : (0 : ℤ) ≤ q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hG hq0]

/-! ### Assembly -/

/-- `Can464.b2_bound` from Glied 1 and Glied 11 (column `c = 0`, a least frequent symbol). The
proof is complete; since round 11 `glied1` and `glied11_y` are proved as well. -/
theorem b2_bound_of_glieder (t q N : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t)
    (A : Fin N → Fin (t + 2) → Fin q) (hA : IsCoveringArray N t (t + 2) q A) :
    q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t) := by
  obtain ⟨T, -, hT⟩ :=
    (univ : Finset (Fin (t + 2))).exists_subset_card_eq (n := t) (by simp)
  refine ⟨(glied1 A hA T hT).2.2.2, ?_⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨α, hα⟩ := Finite.exists_min (symCount A ⟨0, by omega⟩)
  exact glied11_y hq hqt A hA ⟨0, by omega⟩ α hα

end Can464.B2
