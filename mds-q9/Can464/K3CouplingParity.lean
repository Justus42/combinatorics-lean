/-
Proof of the abstract parity lemma of `K3CouplingChallenge.lean` (Glied 4 of
`docs/fernziel/K3_LEAN_MACHBARKEIT.md`; source `R1_KOPPLUNG_SUPERLINEAR.md` §3.1–§3.4), commissioned
by `Justus42/covering-arrays-theory`, `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_A.md`.

Route (all counts are over block indices, so repeated blocks are allowed):
* (3.1) `Σ_{y ≠ x} λ(x, y) = q ρ(x)` from the block size (`sum_pairDeg_erase`).
* Incidence count (3.4) in the form `Σ_b h_b = Σ_{x ∈ X} ρ(x)` and
  `Σ_b h_b² = Σ_{x, y ∈ X} λ(x, y) ≥ Σ_{x ∈ X} ρ(x) + (q + 2)(q + 1)`, with `h_b = |B_b ∩ X|`;
  together with the pointwise bound `1_{h odd} ≤ 4 C(h, 3) + 2h − h²` this gives
  `o ≤ 4T + D` (`odd_le`), where `o` is the number of odd blocks. The term `−2E` of (3.4) is
  dropped at once (`E ≥ 0`).
* Parity (3.2), (3.3): an outer point `p ∉ X` with `Σ_{x ∈ X} (λ(p, x) − 1) = 0` has
  `Σ_{b ∋ p} h_b = |X| = q + 2`, which is odd (here `q` odd is used), so `p` lies in an odd block
  (`outer_point`). Summed over the `q² − 1` outer points, with at most `q` outer points in an odd
  block and `Σ_{p ∉ X} Σ_{x ∈ X} (λ(p, x) − 1) ≤ q D` (by (3.1); the term `−2E` is again dropped):
  `q o ≥ q² − 1 − q D` (`outer_le`).
* Together: `4q T + 2q D ≥ q² − 1` (`parityLemma`).
-/
module

public import Mathlib
public import Can464.K3CouplingChallenge

@[expose] public section

namespace Can464.K3Coupling

open Finset

universe u v

/-! ### Small tools -/

/-- Double counting of a relation between two finite sets. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ s, (t.filter fun b => R a b).card = ∑ b ∈ t, (s.filter fun a => R a b).card := by
  simp only [card_filter]
  exact Finset.sum_comm

theorem choose_three_mul' (n : ℕ) (hn : 2 ≤ n) :
    ((n.choose 3 : ℕ) : ℤ) * 6 = n * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  have h' := congrArg (fun m : ℕ => (m : ℤ)) h
  push_cast at h' ⊢
  linear_combination -h'

/-- Pointwise bound of §3.4: `h(h − 2) + 1_{h odd} ≤ 4 C(h, 3)` for `h ≥ 3`, and the terms
`h = 0, 1, 2` of the identity (3.4), written for all `h` at once. -/
theorem odd_indicator_le (h : ℕ) :
    (if Odd h then (1 : ℤ) else 0) ≤ 4 * ((h.choose 3 : ℕ) : ℤ) + 2 * (h : ℤ) - (h : ℤ) ^ 2 := by
  rcases h with _ | _ | _ | h
  · simp
  · norm_num [Nat.choose]
  · norm_num [Nat.choose, Nat.odd_iff]
  · have h6 := choose_three_mul' (h + 3) (by omega)
    have hodd : (if Odd (h + 3) then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
    push_cast at h6 ⊢
    nlinarith [sq_nonneg ((h : ℤ)), mul_nonneg (Int.natCast_nonneg h) (sq_nonneg ((h : ℤ)))]

/-! ### Block counts -/

section Parity

variable {P : Type u} {ι : Type v} [Fintype P] [DecidableEq P] [Fintype ι]

/-- `λ(x, y)`: the number of block indices `b` with `x, y ∈ B b`. -/
def pairDeg (B : ι → Finset P) (x y : P) : ℕ :=
  (univ.filter fun b => x ∈ B b ∧ y ∈ B b).card

omit [Fintype P] in
theorem pairDeg_comm (B : ι → Finset P) (x y : P) : pairDeg B x y = pairDeg B y x := by
  unfold pairDeg
  simp only [and_comm]

omit [Fintype P] in
theorem pairDeg_self (B : ι → Finset P) (x : P) : pairDeg B x x = blockDegree B x := by
  unfold pairDeg blockDegree
  simp only [and_self]

omit [Fintype P] in
theorem one_le_pairDeg (B : ι → Finset P) (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b)
    {x y : P} (h : x ≠ y) : 1 ≤ pairDeg B x y := by
  obtain ⟨b, hb⟩ := hcov x y h
  exact Finset.card_pos.mpr ⟨b, by simp [hb]⟩

/-- **(3.1)** `Σ_{y ≠ x} λ(x, y) = q ρ(x)` for blocks of size `q + 1`. -/
theorem sum_pairDeg_erase (q : ℕ) (B : ι → Finset P) (hB : ∀ b, (B b).card = q + 1) (x : P) :
    ∑ y ∈ univ.erase x, pairDeg B x y = q * blockDegree B x := by
  unfold pairDeg
  rw [sum_card_filter_comm (univ.erase x) univ (fun y b => x ∈ B b ∧ y ∈ B b)]
  have hb : ∀ b, ((univ.erase x).filter fun y => x ∈ B b ∧ y ∈ B b).card
      = if x ∈ B b then q else 0 := by
    intro b
    split_ifs with hx
    · have : ((univ.erase x).filter fun y => x ∈ B b ∧ y ∈ B b) = (B b).erase x := by
        ext y
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        tauto
      rw [this, card_erase_of_mem hx, hB]
      simp
    · simp [hx]
  simp only [hb, blockDegree, card_filter, mul_sum, mul_ite, mul_one, mul_zero]

omit [Fintype P] [Fintype ι] in
/-- `h_b = |B_b ∩ X|` as a count over `X`. -/
theorem card_inter_eq (B : ι → Finset P) (X : Finset P) (b : ι) :
    (B b ∩ X).card = (X.filter fun x => x ∈ B b).card := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_comm]

omit [Fintype P] in
/-- First incidence count: `Σ_b h_b = Σ_{x ∈ X} ρ(x)`. -/
theorem sum_h (B : ι → Finset P) (X : Finset P) :
    ∑ b, (B b ∩ X).card = ∑ x ∈ X, blockDegree B x := by
  simp only [card_inter_eq, blockDegree]
  exact sum_card_filter_comm univ X (fun b x => x ∈ B b)

omit [Fintype P] in
/-- Second incidence count: `Σ_b h_b² = Σ_{x, y ∈ X} λ(x, y)`. -/
theorem sum_h_sq (B : ι → Finset P) (X : Finset P) :
    ∑ b, (B b ∩ X).card ^ 2 = ∑ x ∈ X, ∑ y ∈ X, pairDeg B x y := by
  have hsq : ∀ b, (B b ∩ X).card ^ 2
      = ∑ x ∈ X, ∑ y ∈ X, (if x ∈ B b ∧ y ∈ B b then 1 else 0) := by
    intro b
    rw [card_inter_eq, card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ B b <;> by_cases hy : y ∈ B b <;> simp [hx, hy]
  simp only [hsq, pairDeg, card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

omit [Fintype P] in
/-- Lower bound for the second incidence count:
`Σ_{x, y ∈ X} λ(x, y) ≥ Σ_{x ∈ X} ρ(x) + |X|(|X| − 1)` (every pair is covered). -/
theorem sum_pairDeg_ge (B : ι → Finset P)
    (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) (X : Finset P) :
    (∑ x ∈ X, (blockDegree B x : ℤ)) + (X.card : ℤ) * ((X.card : ℤ) - 1)
      ≤ ∑ x ∈ X, ∑ y ∈ X, (pairDeg B x y : ℤ) := by
  have hx : ∀ x ∈ X, (blockDegree B x : ℤ) + ((X.card : ℤ) - 1)
      ≤ ∑ y ∈ X, (pairDeg B x y : ℤ) := by
    intro x hxX
    rw [← Finset.add_sum_erase X _ hxX, pairDeg_self]
    have h1 : ∑ y ∈ X.erase x, (1 : ℤ) ≤ ∑ y ∈ X.erase x, (pairDeg B x y : ℤ) := by
      refine sum_le_sum fun y hy => ?_
      have hne : x ≠ y := fun h => (mem_erase.mp hy).1 (h ▸ rfl)
      exact_mod_cast one_le_pairDeg B hcov hne
    have h2 : ∑ y ∈ X.erase x, (1 : ℤ) = (X.card : ℤ) - 1 := by
      rw [sum_const, card_erase_of_mem hxX, nsmul_eq_mul, mul_one]
      have : 1 ≤ X.card := card_pos.mpr ⟨x, hxX⟩
      push_cast [this]
      ring
    linarith
  have := sum_le_sum hx
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
  linarith

omit [Fintype P] in
/-- **`o ≤ 4T + D`** (§3.4 with `E ≥ 0`), `o` the number of blocks meeting `X` in an odd number
of points. -/
theorem odd_le (q : ℕ) (B : ι → Finset P) (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b)
    (X : Finset P) (hX : X.card = q + 2) :
    ((univ.filter fun b => Odd (B b ∩ X).card).card : ℤ)
      ≤ 4 * (transversalTriples B X : ℤ) + transversalExcess q B X := by
  have h1 : ((univ.filter fun b => Odd (B b ∩ X).card).card : ℤ)
      ≤ ∑ b, (4 * (((B b ∩ X).card.choose 3 : ℕ) : ℤ) + 2 * ((B b ∩ X).card : ℤ)
          - ((B b ∩ X).card : ℤ) ^ 2) := by
    rw [card_filter]
    push_cast
    exact sum_le_sum fun b _ => odd_indicator_le _
  have hsum : ∑ b, ((B b ∩ X).card : ℤ) = ∑ x ∈ X, (blockDegree B x : ℤ) := by
    exact_mod_cast sum_h B X
  have hsq : ∑ b, ((B b ∩ X).card : ℤ) ^ 2 = ∑ x ∈ X, ∑ y ∈ X, (pairDeg B x y : ℤ) := by
    exact_mod_cast sum_h_sq B X
  have hge := sum_pairDeg_ge B hcov X
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum, hsq] at h1
  have hT : (transversalTriples B X : ℤ) = ∑ b, (((B b ∩ X).card.choose 3 : ℕ) : ℤ) := by
    simp [transversalTriples]
  have hD : transversalExcess q B X
      = ∑ x ∈ X, (blockDegree B x : ℤ) - (X.card : ℤ) * ((q : ℤ) + 1) := by
    simp [transversalExcess, sum_sub_distrib, sum_const]
  rw [hT, hD]
  rw [hX] at hge ⊢
  push_cast at hge ⊢
  nlinarith

omit [Fintype P] in
/-- **Parity step (3.2)** for one outer point `p ∉ X`: `p` lies in an odd block, or
`Σ_{x ∈ X} (λ(p, x) − 1) ≥ 1`. Here `|X| = q + 2` odd is used. -/
theorem outer_point (q : ℕ) (hodd : Odd q) (B : ι → Finset P)
    (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) (X : Finset P) (hX : X.card = q + 2)
    (p : P) (hp : p ∉ X) :
    1 ≤ ((univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ)
        + ∑ x ∈ X, ((pairDeg B p x : ℤ) - 1) := by
  have hnn : ∀ x ∈ X, 0 ≤ (pairDeg B p x : ℤ) - 1 := by
    intro x hx
    have hne : p ≠ x := fun h => hp (h ▸ hx)
    have := one_le_pairDeg B hcov hne
    omega
  by_contra hcon
  rw [not_le] at hcon
  have hs0 : 0 ≤ ∑ x ∈ X, ((pairDeg B p x : ℤ) - 1) := sum_nonneg hnn
  have hf : (univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card = 0 := by
    have : (0 : ℤ) ≤ ((univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ) :=
      Int.natCast_nonneg _
    omega
  have hs : ∑ x ∈ X, ((pairDeg B p x : ℤ) - 1) = 0 := by
    have : (0 : ℤ) ≤ ((univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ) :=
      Int.natCast_nonneg _
    omega
  -- `Σ_{x ∈ X} λ(p, x) = |X|`
  have hsumX : ∑ x ∈ X, pairDeg B p x = q + 2 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hX] at hs
    push_cast at hs
    have : (∑ x ∈ X, (pairDeg B p x : ℤ)) = ((q + 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- double count: `Σ_{b ∋ p} h_b = Σ_{x ∈ X} λ(p, x)`
  have hdc : ∑ b ∈ univ.filter (fun b => p ∈ B b), (B b ∩ X).card
      = ∑ x ∈ X, pairDeg B p x := by
    simp only [card_inter_eq, pairDeg]
    rw [sum_card_filter_comm (univ.filter fun b => p ∈ B b) X (fun b x => x ∈ B b)]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.filter_filter]
  -- every block through `p` is even
  have heven : ∀ b ∈ univ.filter (fun b => p ∈ B b), Even (B b ∩ X).card := by
    intro b hb
    rw [← Nat.not_odd_iff_even]
    intro hob
    have : b ∈ univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b := by
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨hob, hb⟩
    rw [card_eq_zero] at hf
    simp [hf] at this
  have hev : Even (q + 2) := by
    rw [← hsumX, ← hdc]
    exact Finset.even_sum _ heven
  exact (Nat.not_even_iff_odd.mpr (hodd.add_even even_two)) hev

/-- **(3.3)** `q o ≥ q² − 1 − q D`, summed over the `q² − 1` outer points. -/
theorem outer_le (q : ℕ) (hodd : Odd q) (B : ι → Finset P)
    (hP : Fintype.card P = q ^ 2 + q + 1) (hB : ∀ b, (B b).card = q + 1)
    (hcov : ∀ p p' : P, p ≠ p' → ∃ b, p ∈ B b ∧ p' ∈ B b) (X : Finset P) (hX : X.card = q + 2) :
    (q : ℤ) ^ 2 - 1
      ≤ (q : ℤ) * ((univ.filter fun b => Odd (B b ∩ X).card).card : ℤ)
        + (q : ℤ) * transversalExcess q B X := by
  -- number of outer points
  have hXc : (Xᶜ.card : ℤ) = (q : ℤ) ^ 2 - 1 := by
    have := Finset.card_compl_add_card X
    rw [hP, hX] at this
    have : (Xᶜ.card : ℤ) + ((q + 2 : ℕ) : ℤ) = ((q ^ 2 + q + 1 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this
    linarith
  -- sum of the parity steps
  have h1 : (q : ℤ) ^ 2 - 1
      ≤ ∑ p ∈ Xᶜ, (((univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ)
          + ∑ x ∈ X, ((pairDeg B p x : ℤ) - 1)) := by
    rw [← hXc, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_le_sum fun p hp => outer_point q hodd B hcov X hX p (mem_compl.mp hp)
  rw [sum_add_distrib] at h1
  -- odd blocks contain at most `q` outer points
  have h2 : ∑ p ∈ Xᶜ, ((univ.filter fun b => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ)
      ≤ (q : ℤ) * ((univ.filter fun b => Odd (B b ∩ X).card).card : ℤ) := by
    have hdc := sum_card_filter_comm Xᶜ univ (fun p b => Odd (B b ∩ X).card ∧ p ∈ B b)
    have hle : ∀ b ∈ (univ : Finset ι),
        ((Xᶜ.filter fun p => Odd (B b ∩ X).card ∧ p ∈ B b).card : ℤ)
          ≤ if Odd (B b ∩ X).card then (q : ℤ) else 0 := by
      intro b _
      split_ifs with hob
      · have hsub : (Xᶜ.filter fun p => Odd (B b ∩ X).card ∧ p ∈ B b) ⊆ B b \ X := by
          intro p hp
          simp only [mem_filter, mem_compl] at hp
          exact mem_sdiff.mpr ⟨hp.2.2, hp.1⟩
        have hc := card_le_card hsub
        have hsd := Finset.card_sdiff_add_card_inter (B b) X
        rw [hB] at hsd
        have hpos : 1 ≤ (B b ∩ X).card := hob.pos
        have : (Xᶜ.filter fun p => Odd (B b ∩ X).card ∧ p ∈ B b).card ≤ q := by omega
        exact_mod_cast this
      · rw [Finset.filter_false_of_mem (fun p _ h => hob h.1)]
        simp
    have := sum_le_sum hle
    rw [← Nat.cast_sum] at this ⊢
    rw [hdc]
    refine this.trans (le_of_eq ?_)
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  -- pair excesses at outer points, by (3.1)
  have h3 : ∑ p ∈ Xᶜ, ∑ x ∈ X, ((pairDeg B p x : ℤ) - 1) ≤ (q : ℤ) * transversalExcess q B X := by
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ X, ∑ p ∈ Xᶜ, ((pairDeg B p x : ℤ) - 1)
        ≤ (q : ℤ) * ((blockDegree B x : ℤ) - ((q : ℤ) + 1)) := by
      intro x hxX
      have hsub : Xᶜ ⊆ univ.erase x := by
        intro p hp
        simp only [mem_compl] at hp
        exact mem_erase.mpr ⟨fun h => hp (h ▸ hxX), mem_univ _⟩
      have hle : ∑ p ∈ Xᶜ, ((pairDeg B p x : ℤ) - 1)
          ≤ ∑ p ∈ univ.erase x, ((pairDeg B p x : ℤ) - 1) := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        have hne : p ≠ x := (mem_erase.mp hp).1
        have := one_le_pairDeg B hcov hne
        omega
      have heq : ∑ p ∈ univ.erase x, ((pairDeg B p x : ℤ) - 1)
          = (q : ℤ) * ((blockDegree B x : ℤ) - ((q : ℤ) + 1)) := by
        have h31 := sum_pairDeg_erase q B hB x
        simp only [pairDeg_comm B _ x]
        rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ x), card_univ, hP]
        have : ∑ p ∈ univ.erase x, (pairDeg B x p : ℤ) = (q : ℤ) * (blockDegree B x : ℤ) := by
          exact_mod_cast h31
        rw [this]
        simp only [nsmul_eq_mul, mul_one]
        push_cast [show 1 ≤ q ^ 2 + q + 1 by omega]
        ring
      linarith
    refine (sum_le_sum hx).trans (le_of_eq ?_)
    rw [transversalExcess, mul_sum]
  linarith

/-- **Abstract parity lemma** (statement `ParityLemma` of `K3CouplingChallenge.lean`). -/
theorem parityLemma : ParityLemma.{u, v} := by
  intro P ι _ _ _ q B X hodd hP hB hcov hX
  have ho := odd_le q B hcov X hX
  have hout := outer_le q hodd B hP hB hcov X hX
  have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have := mul_le_mul_of_nonneg_left ho hq
  nlinarith

end Parity

end Can464.K3Coupling
