/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.IsoN
public import MdsQ9.Chain.Reps6

/-!
# The representatives of B6 are codes

`isCode_rep6`: each of the 15 lists `rep6 p` is a code of length 8 with 81 words and minimum
distance 7 (two words agree in at most one coordinate), so the hypothesis of
`no_code_t5_of_B6` names 15 codes of the right kind.
-/

@[expose] public section

namespace MdsQ9.Chain

theorem pw6_00 : rep6W00.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_01 : rep6W01.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_02 : rep6W02.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_03 : rep6W03.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_04 : rep6W04.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_05 : rep6W05.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_06 : rep6W06.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_07 : rep6W07.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_08 : rep6W08.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_09 : rep6W09.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_10 : rep6W10.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_11 : rep6W11.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_12 : rep6W12.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_13 : rep6W13.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel
theorem pw6_14 : rep6W14.Pairwise fun a b => agr 8 a b + 7 ≤ 8 := by decide +kernel

/-- The 15 representatives are `(8, 81, 7)` codes. -/
theorem isCode_rep6 : ∀ p < 15, IsCode (rep6 p) 81 7 := by
  intro p hp
  interval_cases p
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_00
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_01
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_02
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_03
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_04
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_05
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_06
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_07
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_08
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_09
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_10
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_11
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_12
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_13
  · exact isCode_ofListN 8 7 (by norm_num) _ pw6_14

end MdsQ9.Chain
