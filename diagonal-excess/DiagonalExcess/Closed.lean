/-
Copyright (c) 2027 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import Can464.Solution
public import DiagonalExcess.Defs

/-!
# (D2) closed form `f_q(t)` and (D4) the window `q ≤ t ≤ 2q − 2`

Both on top of the copied Satz B2 (`Can464.Solution.b2_bound`), in the notation of `Can464`:
`u = t + 1`, `s = q − 1`, `J = C(u, 2)`, `x = N − q^t`, `y = ⌊x/q⌋`, `r = y mod s`.

* `linear_b2` (D2, integer form; `docs/fernziel/R3_DIAGONALE.md`, (D2)): since `q J − u s ≥ 0`,
  `q y ≤ x` and `J r (s − r) ≥ 0`, inequality (1) of B2 gives
  `q^t (q − 1)(u − q) ≤ (q J + u − q) x`, using `q t − u (q − 1) = u − q`.
* `fB2_le_max`, `fB2_at_max` (D2, maximum): `q J + u − q − (u − q)(2q² − q + 1)
  = (q/2)(u − (2q − 1))(u − 2q) ≥ 0` for integers `u`, with equality at `u = 2q − 1, 2q`.
* `middle_of_linear` (D4, Nr. 313, first part): for `q ≤ t ≤ 2q − 2`, `J ≤ (2q − 1)(q − 1)`, so the
  denominator is at most `(q − 1)(2q² − q + 1) ≤ 3q²(q − 1)`.
-/

@[expose] public section

namespace DiagonalExcess.Closed

open Can464

/-- `2 C(t + 1, 2) = (t + 1) t`, in `ℕ`. -/
theorem choose_two_mul_two (t : ℕ) : (t + 1).choose 2 * 2 = (t + 1) * t := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  apply Nat.div_mul_cancel
  rw [mul_comm]
  exact (Nat.even_mul_succ_self t).two_dvd

/-- The same identity in `ℤ`. -/
theorem choose_two_int (t : ℕ) :
    ((((t + 1).choose 2 : ℕ) : ℤ)) * 2 = ((t : ℤ) + 1) * t := by
  have := choose_two_mul_two t
  exact_mod_cast this

/-- The same identity in `ℚ`. -/
theorem choose_two_rat (t : ℕ) :
    ((((t + 1).choose 2 : ℕ) : ℚ)) * 2 = ((t : ℚ) + 1) * t := by
  have := choose_two_mul_two t
  exact_mod_cast this

/-- **(D2), integer form.** For `t ≥ q ≥ 2`, every `CA(N; t, t + 2, q)` satisfies
`0 ≤ N − q^t` and `q^t (q − 1)(t + 1 − q) ≤ (q C(t + 1, 2) + t + 1 − q)(N − q^t)`. -/
theorem linear_b2 (t q N : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t)
    (A : Fin N → Fin (t + 2) → Fin q) (hA : Can464.IsCoveringArray N t (t + 2) q A) :
    0 ≤ (N : ℤ) - (q : ℤ) ^ t ∧
      (q : ℤ) ^ t * ((q : ℤ) - 1) * ((t : ℤ) + 1 - q)
        ≤ ((q : ℤ) * (((t + 1).choose 2 : ℕ) : ℤ) + (t : ℤ) + 1 - q)
            * ((N : ℤ) - (q : ℤ) ^ t) := by
  obtain ⟨hN, hB⟩ := Can464.Solution.b2_bound t q N hq hqt A hA
  have hN' : (0 : ℤ) ≤ (N : ℤ) - (q : ℤ) ^ t := by
    have : ((q ^ t : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    push_cast at this
    linarith
  refine ⟨hN', ?_⟩
  simp only [Can464.dB2, Can464.lhsB2] at hB
  have hJ := choose_two_int t
  set J : ℤ := (((t + 1).choose 2 : ℕ) : ℤ) with hJdef
  set x : ℤ := (N : ℤ) - (q : ℤ) ^ t with hx
  set Q : ℤ := (q : ℤ) with hQ
  set T : ℤ := (t : ℤ) with hT
  have hQ2 : (2 : ℤ) ≤ Q := by rw [hQ]; exact_mod_cast hq
  have hQT : Q ≤ T := by rw [hQ, hT]; exact_mod_cast hqt
  set s : ℤ := Q - 1 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set y : ℤ := x / Q with hy
  set r : ℤ := y % s with hr
  have hyx : Q * y ≤ x := Int.mul_ediv_self_le (by linarith)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by linarith)
  have hrs : r < s := Int.emod_lt_of_pos _ hs0
  have hJ0 : 0 ≤ J := by rw [hJdef]; positivity
  -- `q J − u s ≥ 0`: `2 (q J − u s) = (T + 1)(Q T − 2 s) ≥ 0`
  have hcoef0 : 0 ≤ Q * J - (T + 1) * s := by
    have h2 : 2 * (Q * J - (T + 1) * s) = (T + 1) * (Q * T - 2 * s) := by
      rw [hs]; linear_combination Q * hJ
    have : 0 ≤ (T + 1) * (Q * T - 2 * s) := by
      apply mul_nonneg <;> nlinarith
    linarith
  have hrem : 0 ≤ J * r * (s - r) := by
    have : 0 ≤ s - r := by linarith
    positivity
  have h1 : (Q * J - (T + 1) * s) * (Q * y) ≤ (Q * J - (T + 1) * s) * x :=
    mul_le_mul_of_nonneg_left hyx hcoef0
  have hD : Q ^ t * s * (T + 1 - Q) = Q ^ t * (Q - 1) * (T + 1 - Q) := by rw [hs]
  rw [hD] at hB
  have hQ0 : 0 ≤ Q := by linarith
  have hQrem : 0 ≤ Q * (J * r * (s - r)) := mul_nonneg hQ0 hrem
  nlinarith

/-- The denominator of `f_q(t)` is positive for `t ≥ q ≥ 1`. -/
theorem den_pos (q t : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
    0 < (q : ℚ) * ((t + 1).choose 2 : ℕ) + (t : ℚ) + 1 - q := by
  have hJ0 : (0 : ℚ) ≤ ((t + 1).choose 2 : ℕ) := by positivity
  have : (q : ℚ) ≤ t := by exact_mod_cast hqt
  have : (0 : ℚ) ≤ q := by positivity
  nlinarith

/-- **(D2), rational form.** For `t ≥ q ≥ 2`, every `CA(N; t, t + 2, q)` satisfies
`f_q(t) ≤ (N − q^t)/q^t`. -/
theorem excess_ge_fB2 (t q N : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t)
    (A : Fin N → Fin (t + 2) → Fin q) (hA : Can464.IsCoveringArray N t (t + 2) q A) :
    fB2 q t ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t := by
  obtain ⟨-, h⟩ := linear_b2 t q N hq hqt A hA
  have h' : ((q : ℚ) ^ t * ((q : ℚ) - 1) * ((t : ℚ) + 1 - q)
      ≤ ((q : ℚ) * (((t + 1).choose 2 : ℕ) : ℚ) + (t : ℚ) + 1 - q) * ((N : ℚ) - (q : ℚ) ^ t)) := by
    exact_mod_cast h
  have hd := den_pos q t (by omega) hqt
  have hp : (0 : ℚ) < (q : ℚ) ^ t := by positivity
  unfold fB2
  rw [div_le_div_iff₀ hd hp]
  nlinarith

/-- **(D2), maximum.** For `t ≥ q ≥ 2`, `f_q(t) ≤ (q − 1)/(2q² − q + 1)`. -/
theorem fB2_le_max (q t : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) :
    fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) := by
  have hd := den_pos q t (by omega) hqt
  have hJ := choose_two_rat t
  have hQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℚ) < 2 * (q : ℚ) ^ 2 - q + 1 := by nlinarith
  -- `(t − (2q − 2))(t − (2q − 1)) ≥ 0` for integers `t`
  have hprod : (0 : ℚ) ≤ ((t : ℚ) - (2 * q - 2)) * ((t : ℚ) - (2 * q - 1)) := by
    rcases Nat.lt_or_ge t (2 * q - 1) with h | h
    · have : (t : ℚ) ≤ 2 * q - 2 := by
        have : t + 2 ≤ 2 * q := by omega
        have : ((t + 2 : ℕ) : ℚ) ≤ ((2 * q : ℕ) : ℚ) := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
    · have : (2 * q - 1 : ℚ) ≤ t := by
        have : 2 * q ≤ t + 1 := by omega
        have : ((2 * q : ℕ) : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
  unfold fB2
  rw [div_le_div_iff₀ hd hD0]
  -- difference `= (q − 1) (q/2) (t − (2q − 2))(t − (2q − 1))`
  have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
  have hkey : ((q : ℚ) - 1) * ((q : ℚ) * ((t + 1).choose 2 : ℕ) + (t : ℚ) + 1 - q)
      - ((q : ℚ) - 1) * ((t : ℚ) + 1 - q) * (2 * (q : ℚ) ^ 2 - q + 1)
      = ((q : ℚ) - 1) * ((q : ℚ) / 2) * (((t : ℚ) - (2 * q - 2)) * ((t : ℚ) - (2 * q - 1))) := by
    linear_combination ((q : ℚ) - 1) * (q : ℚ) / 2 * hJ
  have : (0 : ℚ) ≤ ((q : ℚ) - 1) * ((q : ℚ) / 2) *
      (((t : ℚ) - (2 * q - 2)) * ((t : ℚ) - (2 * q - 1))) := by
    have : (0 : ℚ) ≤ (q : ℚ) / 2 := by linarith
    positivity
  linarith

/-- **(D2), the maximum is attained** at `t = 2q − 2` and `t = 2q − 1`. -/
theorem fB2_at_max (q : ℕ) (hq : 2 ≤ q) :
    fB2 q (2 * q - 2) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) ∧
      fB2 q (2 * q - 1) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) := by
  have hQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hD0 : (2 * (q : ℚ) ^ 2 - q + 1) ≠ 0 := by nlinarith
  have ht2 : ((2 * q - 2 : ℕ) : ℚ) = 2 * (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht1 : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hJ2 := choose_two_rat (2 * q - 2)
  have hJ1 := choose_two_rat (2 * q - 1)
  rw [ht2] at hJ2
  rw [ht1] at hJ1
  have hq1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  constructor
  · unfold fB2
    rw [ht2]
    have hden : (q : ℚ) * (((2 * q - 2 + 1).choose 2 : ℕ) : ℚ) + (2 * (q : ℚ) - 2) + 1 - q
        = ((q : ℚ) - 1) * (2 * (q : ℚ) ^ 2 - q + 1) := by
      linear_combination (q : ℚ) / 2 * hJ2
    rw [hden, div_eq_div_iff (mul_ne_zero hq1 hD0) hD0]
    ring
  · unfold fB2
    rw [ht1]
    have hden : (q : ℚ) * (((2 * q - 1 + 1).choose 2 : ℕ) : ℚ) + (2 * (q : ℚ) - 1) + 1 - q
        = (q : ℚ) * (2 * (q : ℚ) ^ 2 - q + 1) := by
      linear_combination (q : ℚ) / 2 * hJ1
    rw [hden, div_eq_div_iff (mul_ne_zero hq0 hD0) hD0]
    ring

/-- **(D4), arithmetic part.** For `2 ≤ q ≤ t ≤ 2q − 2`, `(t − q + 1)/(3q²) ≤ f_q(t)`. -/
theorem middle_le_fB2 (q t : ℕ) (hq : 2 ≤ q) (hqt : q ≤ t) (ht : t ≤ 2 * q - 2) :
    ((t : ℚ) - q + 1) / (3 * (q : ℚ) ^ 2) ≤ fB2 q t := by
  have hd := den_pos q t (by omega) hqt
  have hJ := choose_two_rat t
  have hQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hQT : (q : ℚ) ≤ t := by exact_mod_cast hqt
  have hT : (t : ℚ) ≤ 2 * q - 2 := by
    have : t + 2 ≤ 2 * q := by omega
    have : ((t + 2 : ℕ) : ℚ) ≤ ((2 * q : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  have h3 : (0 : ℚ) < 3 * (q : ℚ) ^ 2 := by positivity
  unfold fB2
  rw [div_le_div_iff₀ h3 hd]
  -- `2 J = t (t + 1) ≤ (2q − 2)(2q − 1)`, so `den ≤ (q − 1)(2q² − q + 1) ≤ 3 q² (q − 1)`
  have hJle : ((((t + 1).choose 2 : ℕ) : ℚ)) * 2 ≤ (2 * (q : ℚ) - 2) * (2 * q - 1) := by
    rw [hJ]; nlinarith
  have hden : (q : ℚ) * ((t + 1).choose 2 : ℕ) + (t : ℚ) + 1 - q ≤ 3 * (q : ℚ) ^ 2 * ((q : ℚ) - 1) := by
    nlinarith
  have hpos : (0 : ℚ) ≤ (t : ℚ) - q + 1 := by linarith
  nlinarith

end DiagonalExcess.Closed
