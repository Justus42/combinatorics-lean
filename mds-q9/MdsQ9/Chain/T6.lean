/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Reps5Ok
public import MdsQ9.Cert.K6.All
public import MdsQ9.Chain.Count
public import MdsQ9.Cert.K62.All

/-!
# Step K6 under B5: no `(11, 9^6, 6)` code

Chain `MDS_Q9_REST_OPUS.md`, step K6 (`t = 6`), hypothesis **B5**: every code of length 7 with 81
words and minimum distance 6 is equivalent to one of the 56 representatives `rep5 p`
(`n07k2-01 … 56`, the species of 5-MOLS(9) of the data set `data/mds_q9`).

* `equiv_t3_6_of_B5` (K6.1): every `(8, 9^3, 6)` code is equivalent to one of the five codes
  `rep3_6 q` (`n08k3-01 … 05`). Proof: shorten to `X ≅ rep5 p` (B5) and move the code so that
  `X = rep5 p`. The prefixes of the words with last symbol `≠ 0` are candidates of `rep5 p`
  (`Cert/K6/C<pp>`, checker `Chain/CandS.lean`); they form one of the listed exact covers of the
  patterns of 3 columns missed by the representative (`Cert/K6/U<pp>`; 52 species have none); in
  each cover, the layers are listed (`Cert/K6/S<pp>_<i>`) and give an image of `rep3_6 q`
  (`Cert/K6/E<pp>`, `Chain/LayersEquiv.lean`).

* `equiv_t4_6_of_B5` (K6.2): every `(9, 9^4, 6)` code is equivalent to one of the three codes
  `rep4_6 r` (`n09k4-01 … 03`). Proof as K6.1, one step up: shorten to `≅ rep3_6 q` (K6.1) and
  normalize. For `n08k3-01` and `n08k3-05` there are no candidates (`Cert/K62/C<q>`, `U<q>`); for
  the other three the 11 664 candidates have exactly two exact covers (`Cert/K62/U<q>`; the
  search tree consists of chains, checked segment by segment, `Chain/Closed.lean`), and each
  cover has 8 layers that give an image of `rep4_6 r` (`Cert/K62/S<q>_<i>`, `E<q>`,
  `Chain/LayersC.lean`).
* `radius_t5_6_of_B5` (count step): every `(10, 9^5, 6)` code has covering radius at most 4.
  Each layer `Y_a` is a `(9, 9^4, 6)` code, so equivalent to some `rep4_6 r` (K6.2); the number
  of words agreeing with every word of `Y_a` in at most 4 coordinates is invariant under
  equivalence (`card_candSet_equiv`) and is `9^5 − 9^4 = 52 488` for each `rep4_6 r`
  (`Cert/K62/N<r>`, checker `Chain/Cand16.lean`); `radius_of_count` (`Chain/Count.lean`).
* `no_code_t6_of_B5` (K6): no `(11, 9^6, 6)` code (`no_code_of_radius`).
-/

@[expose] public section

namespace MdsQ9.Chain

/-- **K6.1 under B5**: every `(8, 9^3, 6)_9` code is equivalent to one of the five codes
`rep3_6 q`. -/
theorem equiv_t3_6_of_B5
    (hB5 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X 81 6 → ∃ p < 56, CodeEquiv X (rep5 p)) :
    ∀ Y : Finset (Fin 8 → Fin 9), IsCode Y (9 ^ 3) 6 → ∃ q < 5, CodeEquiv Y (rep3_6 q) := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (2 + 1)) (7 - 2 + 1) := hY
  obtain ⟨p, hp, σ, π, hrep⟩ := hB5 (shorten Y) (isCode_shorten hY' (by norm_num))
  have hsh : shorten (Y.image (extMap σ π)) = rep5 p := by
    rw [shorten_image_ext, hrep]; rfl
  exact Cert.K6.species hY σ π p hp hsh

/-- **K6.2 under B5**: every `(9, 9^4, 6)_9` code is equivalent to one of the three codes
`rep4_6 r`. -/
theorem equiv_t4_6_of_B5
    (hB5 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X 81 6 → ∃ p < 56, CodeEquiv X (rep5 p)) :
    ∀ Z : Finset (Fin 9 → Fin 9), IsCode Z (9 ^ 4) 6 → ∃ r < 3, CodeEquiv Z (rep4_6 r) := by
  intro Z hZ
  have hZ' : IsCode Z (9 ^ (3 + 1)) (8 - 3 + 1) := hZ
  obtain ⟨q, hq, σ, π, hrep⟩ := equiv_t3_6_of_B5 hB5 (shorten Z) (isCode_shorten hZ' (by norm_num))
  have hsh : shorten (Z.image (extMap σ π)) = rep3_6 q := by
    rw [shorten_image_ext, hrep]; rfl
  exact Cert.K62.species hZ σ π q hq hsh

/-- **Count step under B5**: every `(10, 9^5, 6)_9` code has covering radius at most 4. -/
theorem radius_t5_6_of_B5
    (hB5 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X 81 6 → ∃ p < 56, CodeEquiv X (rep5 p)) :
    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 5) 6 →
      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 4 := by
  intro Y hY
  have hY' : IsCode Y (9 ^ (4 + 1)) (9 - 4 + 1) := hY
  refine radius_of_count (n := 9) (t := 4) (by norm_num) hY' fun a => ?_
  obtain ⟨r, hr, he⟩ := equiv_t4_6_of_B5 hB5 (layer a Y) (isCode_layer hY' (by norm_num) a)
  rw [← card_candSet_equiv he]
  exact Cert.K62.count r hr

/-- **K6 under B5**: there is no `(11, 9^6, 6)_9` code. -/
theorem no_code_t6_of_B5
    (hB5 : ∀ X : Finset (Fin 7 → Fin 9), IsCode X 81 6 → ∃ p < 56, CodeEquiv X (rep5 p)) :
    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 6) 6 :=
  fun C => no_code_of_radius (n := 10) (t := 5) (by norm_num)
    (fun Y hY => radius_t5_6_of_B5 hB5 Y hY) C

end MdsQ9.Chain
