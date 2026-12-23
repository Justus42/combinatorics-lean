/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Reps35Ok
public import MdsQ9.Chain.Count
public import MdsQ9.Cert.K72.All
public import MdsQ9.Cert.K73.All
public import MdsQ9.Cert.K7N.All

/-!
# Step K7 without K7.1, under H7: no `(11, 9^7, 5)` code

Chain `MDS_Q9_REST_OPUS.md`, step K7 (`t = 7`), with the counting step of stage 5a in place of
K7.4/K7.5. Hypothesis **H7** (the result of K7.1, which is not formalized here): every code of
length 7 with `9^3` words and minimum distance 5 is equivalent to one of the six codes
`rep3_5 p` (`n07k3-01 … 06` of the data set `data/mds_q9`).

* `equiv_t4_5_of_H7` (K7.2): every `(8, 9^4, 5)` code is equivalent to one of the six codes
  `rep4_5 q` (`n08k4-01 … 06`). Proof as K6.2: shorten to `≅ rep3_5 p` (H7) and normalize. For
  `n07k3-03` there are no candidates; for the others the candidates (`Cert/K72/C<p>`, checker
  `Chain/CandS.lean`) have the listed exact covers (`Cert/K72/U<p>`, search tree checked segment
  by segment, `Chain/Closed.lean`; `n07k3-06`: none), and each cover has 8 layers that give an
  image of some `rep4_5 q` (`Cert/K72/S<p>_<i>`, `E<p>`, `Chain/LayersC.lean`).
* `equiv_t5_5_of_H7` (K7.3): every `(9, 9^5, 5)` code is equivalent to one of the three codes
  `rep5_5 r` (`n09k5-01 … 03`). As K7.2 one step up (`Cert/K73/`, candidates by the checker with
  4-bit counters, `Chain/Cand16.lean`); for `n08k4-01, 04, 05` there are no candidates, for
  `n08k4-03` and `n08k4-06` the number of candidates is `9^5 − 9^4`, so the cover is forced
  (`prefN_forced`, `Chain/Forced.lean`).
* `radius_t6_5_of_H7` (count step): every `(10, 9^6, 5)` code has covering radius at most 3.
  Each layer is a `(9, 9^5, 5)` code, so equivalent to some `rep5_5 r` (K7.3); at most
  `9^6 − 9^5` words agree with every word of `rep5_5 r` in at most 5 coordinates (`Cert/K7N/N<r>`,
  `cand16_4`, `Chain/Cand16.lean`: 472 392, 0 and 0 words); `radius_of_count`.
* `no_code_t7_of_H7` (K7): no `(11, 9^7, 5)` code (`no_code_of_radius`).
-/

@[expose] public section

namespace MdsQ9.Chain

/-- **K7.2 under H7**: every `(8, 9^4, 5)_9` code is equivalent to one of the six codes
`rep4_5 q`. -/
theorem equiv_t4_5_of_H7
    (hH7 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X (9 ^ 3) 5 → ∃ p < 6, CodeEquiv X (rep3_5 p)) :
    ∀ Y : Finset (Fin 8 → Fin 9), IsCode Y (9 ^ 4) 5 → ∃ q < 6, CodeEquiv Y (rep4_5 q) := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (3 + 1)) (7 - 3 + 1) := hY
  obtain ⟨p, hp, σ, π, hrep⟩ := hH7 (shorten Y) (isCode_shorten hY' (by norm_num))
  have hsh : shorten (Y.image (extMap σ π)) = rep3_5 p := by
    rw [shorten_image_ext, hrep]; rfl
  exact Cert.K72.species hY σ π p hp hsh

/-- **K7.3 under H7**: every `(9, 9^5, 5)_9` code is equivalent to one of the three codes
`rep5_5 r`. -/
theorem equiv_t5_5_of_H7
    (hH7 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X (9 ^ 3) 5 → ∃ p < 6, CodeEquiv X (rep3_5 p)) :
    ∀ Z : Finset (Fin 9 → Fin 9), IsCode Z (9 ^ 5) 5 → ∃ r < 3, CodeEquiv Z (rep5_5 r) := by
  intro Z hZ
  have hZ' : IsCode Z (9 ^ (4 + 1)) (8 - 4 + 1) := hZ
  obtain ⟨q, hq, σ, π, hrep⟩ := equiv_t4_5_of_H7 hH7 (shorten Z) (isCode_shorten hZ' (by norm_num))
  have hsh : shorten (Z.image (extMap σ π)) = rep4_5 q := by
    rw [shorten_image_ext, hrep]; rfl
  exact Cert.K73.species hZ σ π q hq hsh

/-- **Count step under H7**: every `(10, 9^6, 5)_9` code has covering radius at most 3. -/
theorem radius_t6_5_of_H7
    (hH7 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X (9 ^ 3) 5 → ∃ p < 6, CodeEquiv X (rep3_5 p)) :
    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 6) 5 →
      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 3 := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (5 + 1)) (9 - 5 + 1) := hY
  refine radius_of_count (n := 9) (t := 5) (by norm_num) hY' fun a => ?_
  obtain ⟨r, hr, he⟩ := equiv_t5_5_of_H7 hH7 (layer a Y) (isCode_layer hY' (by norm_num) a)
  rw [← card_candSet_equiv he]
  exact Cert.K7N.count r hr

/-- **K7 under H7**: there is no `(11, 9^7, 5)_9` code. -/
theorem no_code_t7_of_H7
    (hH7 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X (9 ^ 3) 5 → ∃ p < 6, CodeEquiv X (rep3_5 p)) :
    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 7) 5 :=
  fun C => no_code_of_radius (n := 10) (t := 6) (by norm_num)
    (fun Y hY => radius_t6_5_of_H7 hH7 Y hY) C

end MdsQ9.Chain
