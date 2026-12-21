/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib

/-!
# `GF(9)`, number codes of its elements, linear codes of length 10

* `F9 = Z₃[i]` with `i² = −1`, as `ZMod 3 × ZMod 3`; `(a, b)` stands for `a + b i`.
* Symbol numbers: `s ∈ {0, …, 8}` stands for `(s mod 3) + ⌊s/3⌋ i` (`decN`, `encF`). This is the
  encoding of the data set `data/mds_q9` of `Justus42/covering-arrays-theory`
  (`s = a + 3b ↔ a + b·i`), so the check matrices below are those of its linear classes.
* `linCode H m`: the words `c : Fin 10 → Fin 9` whose symbols, read in `GF(9)`, satisfy the `m`
  check equations given by the rows of `H` (a list of rows of symbol numbers).
* Scalar lemmas used by the radius checker: multiplication by a nonzero scalar and its inverse.
-/

@[expose] public section

namespace MdsQ9

open Finset

/-- `GF(9) = Z₃[i]` with `i² = −1`; `(a, b)` stands for `a + b i`. -/
abbrev F9 := ZMod 3 × ZMod 3

/-- Multiplication in `GF(9)`. -/
def mulF (x y : F9) : F9 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The element with symbol number `n` (`n mod 3 + ⌊n/3⌋ i`). -/
def decN (n : ℕ) : F9 := (((n % 3 : ℕ) : ZMod 3), ((n / 3 % 3 : ℕ) : ZMod 3))

/-- The symbol number of an element. -/
def encF (x : F9) : ℕ := x.1.val + 3 * x.2.val

/-- A symbol of `Fin 9` as an element of `GF(9)`. -/
def toF (s : Fin 9) : F9 := decN s

/-- Entry `(r, j)` of the check matrix given as a list of rows of symbol numbers. -/
def hEntry (H : List (List ℕ)) (r j : ℕ) : F9 := decN ((H.getD r []).getD j 0)

/-- The linear code of length 10 over `GF(9)` with the `m` check rows of `H`, as words over
`Fin 9` (symbol numbers). -/
def linCode (H : List (List ℕ)) (m : ℕ) : Finset (Fin 10 → Fin 9) :=
  univ.filter fun c => ∀ r < m, ∑ j : Fin 10, mulF (hEntry H r j) (toF (c j)) = 0

/-! ### Arithmetic facts, all by finite check -/

theorem mulF_add (h x y : F9) : mulF h (x + y) = mulF h x + mulF h y := by
  simp only [mulF, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem mulF_zero (h : F9) : mulF h 0 = 0 := by
  simp [mulF]

theorem mulF_sub (h x y : F9) : mulF h (x - y) = mulF h x - mulF h y := by
  simp only [mulF, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

theorem mulF_sum {ι : Type} (s : Finset ι) (h : F9) (f : ι → F9) :
    mulF h (∑ i ∈ s, f i) = ∑ i ∈ s, mulF h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulF_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, mulF_add, ih]

theorem mulF_left_comm (a b x : F9) : mulF a (mulF b x) = mulF b (mulF a x) := by
  simp only [mulF, Prod.mk.injEq]
  constructor <;> ring

theorem mulF_assoc (a b x : F9) : mulF a (mulF b x) = mulF (mulF a b) x := by
  simp only [mulF, Prod.mk.injEq]
  constructor <;> ring

theorem mulF_one (x : F9) : mulF (1, 0) x = x := by
  simp [mulF]

/-- Inverse of a nonzero element: `x⁷`, since `x⁸ = 1`. -/
def invF (x : F9) : F9 := mulF x (mulF x (mulF x (mulF x (mulF x (mulF x x)))))

theorem mulF_invF : ∀ x : F9, x ≠ 0 → mulF (invF x) x = (1, 0) := by
  decide

theorem toF_injective : Function.Injective toF := by
  decide

theorem encF_lt (x : F9) : encF x < 9 := by
  revert x; decide

theorem decN_encF (x : F9) : decN (encF x) = x := by
  revert x; decide

theorem encF_decN : ∀ n < 9, encF (decN n) = n := by
  decide

theorem encF_one : encF (1, 0) = 1 := by
  decide

theorem encF_eq_zero (x : F9) : encF x = 0 ↔ x = 0 := by
  revert x; decide

/-- Every element is a symbol of `Fin 9`. -/
theorem toF_surjective : Function.Surjective toF := by
  decide

end MdsQ9
