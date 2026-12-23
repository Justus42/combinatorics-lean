/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Cand16
public import MdsQ9.Chain.LayersC

/-!
# Tables with 4-bit fields, checked slice by slice (stage 5b, part 1)

The tables `tab16 R j v`, `top16 R` and `root16 b R` of the count step for `t = 7` have one 4-bit
field per word of a code with 59 049 words. One `decide` over the whole code needs more than
6 GiB. Here a table `X` is checked block by block instead: the block `A` of the code at offset
`o` (in fields) is compared with the slice `X / 16^o % 16^|A|`, and `slice16` joins two adjacent
slices, for every function `f` of a list with `f (A ++ B) = f A + 16^|A| · f B`.

The same for the column masks of the union cover of K7.3 over 104 976 candidates:
`bitChkRow_append_of` checks a row of `maskChk_of_rows` block by block.
-/

@[expose] public section

namespace MdsQ9.Chain

/-- Two adjacent slices of `X` give the slice of the concatenation. -/
theorem slice16 {f : List ℕ → ℕ} (hf : ∀ A B : List ℕ, f (A ++ B) = f A + 16 ^ A.length * f B)
    {X o1 o2 n1 n2 n : ℕ} {A B : List ℕ} (hA1 : A.length = n1) (ho : o1 + n1 = o2)
    (hn : n1 + n2 = n) (hA : X / 16 ^ o1 % 16 ^ n1 = f A) (hB : X / 16 ^ o2 % 16 ^ n2 = f B) :
    X / 16 ^ o1 % 16 ^ n = f (A ++ B) := by
  subst hA1 ho hn
  rw [hf, ← hA, ← hB, pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul, ← pow_add]

/-- A slice of `Y` is a slice of every `X = Y` (keeps a table given by a literal out of the
unification of `slice16`). -/
theorem slice_of_eq {f : List ℕ → ℕ} {X Y o n : ℕ} {A : List ℕ} (h : X = Y)
    (hY : Y / 16 ^ o % 16 ^ n = f A) : X / 16 ^ o % 16 ^ n = f A := h ▸ hY

/-- The whole table from the slice at offset 0, for a table below `16 ^ n`. -/
theorem eq_of_slice16 {f : List ℕ → ℕ} {X n : ℕ} {R : List ℕ} (hX : X < 16 ^ n)
    (h : X / 16 ^ 0 % 16 ^ n = f R) : X = f R := by
  rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hX] at h
  exact h

theorem bitChkRow_append (j : ℕ) (M : List (List ℕ)) :
    ∀ (A B : List ℕ) (v : ℕ),
      bitChkRow j M v (A ++ B) = (bitChkRow j M v A && bitChkRow j M (v + A.length) B)
  | [], B, v => by simp [bitChkRow]
  | x :: A, B, v => by
    simp only [List.cons_append, bitChkRow, bitChkRow_append j M A B (v + 1), Bool.and_assoc,
      List.length_cons]
    rw [show v + 1 + A.length = v + (A.length + 1) by omega]

/-- A row of the bit check, block by block. -/
theorem bitChkRow_append_of {j : ℕ} {M : List (List ℕ)} {v w : ℕ} {A B : List ℕ}
    (hw : v + A.length = w) (hA : bitChkRow j M v A = true) (hB : bitChkRow j M w B = true) :
    bitChkRow j M v (A ++ B) = true := by
  rw [bitChkRow_append, hA, hw, hB]
  rfl

end MdsQ9.Chain
