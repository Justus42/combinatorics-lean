/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import MdsQ9.Reduction.Small
public import Can464.DSmallFurediSaneBridge

/-!
# Stage 1: the conjecture `E` follows from the four length-11 cases `t = 4, …, 7`

* `no_code_t3` (T3): there is no `(11, 9³, 9)` code. Its words, in any order, form a
  `CA(729; 3, 11, 9)` (any three coordinates take every triple of values), against Theorem D of
  `bush-excess` (`Can464.DSmall.satzDUnconditional`, copied unchanged): `N ≥ 9³ + D(9) = 746`.
* `mdsConjectureQ9_of_length_eleven`: reduction R0. An `(n, 9^k, n − k + 1)` code with `n ≥ 11`,
  `k ≥ 2`, `d ≥ 3` is moved to the alphabet `Fin 9` and punctured to length 11 (`k ≤ 8`) or to
  length `k + 2` (`k ≥ 9`). The cases `k = 2, 3, 8` and `k ≥ 9` are T2, T3, T8 and sphere packing;
  the cases `k = 4, …, 7` are the hypothesis.
-/

@[expose] public section

namespace MdsQ9

open Finset

/-! ### T3 -/

/-- **T3**: there is no `(11, 9³, 9)` code over `Fin 9` (Bush's bound `t = 3`, through Theorem D
of `bush-excess`). -/
theorem no_code_t3 (C : Finset (Fin 11 → Fin 9)) : ¬ IsCode C (9 ^ 3) (11 - 3 + 1) := by
  intro hC
  have hcard : C.card = 729 := hC.1
  let A : Fin 729 → Fin (9 + 2) → Fin 9 := fun i => (C.equivFin.symm (Fin.cast hcard.symm i)).1
  have hCA : Can464.DSmall.IsCoveringArray 729 3 (9 + 2) 9 A := by
    intro T hT u
    let ρ : C → (T → Fin 9) := fun y c => y.1 c
    have hinj : Function.Injective ρ := by
      intro y y' h
      apply Subtype.ext
      apply eq_of_agree (k := 3) hC (by norm_num) T hT y.2 y'.2
      intro j hj
      exact congrFun h ⟨j, hj⟩
    have hbij : Function.Bijective ρ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      simp [hcard, hT]
    obtain ⟨y, hy⟩ := hbij.2 u
    refine ⟨Fin.cast hcard (C.equivFin y), fun c => ?_⟩
    have hA : A (Fin.cast hcard (C.equivFin y)) = y.1 := by
      simp only [A, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    rw [hA]
    exact congrFun hy c
  have hD := Can464.DSmall.satzDUnconditional 9 729 A (by decide) (by norm_num) hCA
  have h17 : Can464.DSmall.dBound 9 = 17 := by decide
  omega

/-! ### Reduction R0 -/

/-- Puncturing from length `n` down to length `n' ≤ n`. -/
theorem exists_puncture_to {α : Type} [DecidableEq α] {M n d : ℕ} (n' : ℕ)
    (C : Finset (Fin n → α)) (hC : IsCode C M d) (hn : n' ≤ n) (hd : n - n' + 1 ≤ d) :
    ∃ C' : Finset (Fin n' → α), IsCode C' M (d - (n - n')) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨C', hC'⟩ := exists_puncture s n' d C hC (by omega)
  exact ⟨C', by rwa [show n' + s - n' = s by omega]⟩

/-- **Stage 1** (R0 with T2, T3, T8 and sphere packing): if there is no `(11, 9^t, 12 − t)` code
over `Fin 9` for `t = 4, …, 7`, then `E` holds. -/
theorem mdsConjectureQ9_of_length_eleven
    (h : ∀ t : ℕ, 4 ≤ t → t ≤ 7 → ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ t) (12 - t)) :
    MdsConjectureQ9 := by
  intro α _ _ hα n k C hk hd hC
  by_contra hn
  have hn : 11 ≤ n := by omega
  have hC9 := isCode_transport (Fintype.equivFinOfCardEq hα) hC
  by_cases hk9 : 9 ≤ k
  · obtain ⟨C', hC'⟩ := exists_puncture_to (k + 2) _ hC9 (by omega) (by omega)
    rw [show n - k + 1 - (n - (k + 2)) = 3 by omega] at hC'
    exact no_code_large k hk9 C' hC'
  · obtain ⟨C', hC'⟩ := exists_puncture_to 11 _ hC9 hn (by omega)
    rw [show n - k + 1 - (n - 11) = 12 - k by omega] at hC'
    have hk8 : k ≤ 8 := by omega
    interval_cases k
    · exact no_code_t2 C' hC'
    · exact no_code_t3 C' hC'
    · exact h 4 le_rfl (by norm_num) C' hC'
    · exact h 5 (by norm_num) (by norm_num) C' hC'
    · exact h 6 (by norm_num) (by norm_num) C' hC'
    · exact h 7 (by norm_num) le_rfl C' hC'
    · exact no_code_t8 C' hC'

end MdsQ9
