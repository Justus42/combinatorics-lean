/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Reps5Ok
public import MdsQ9.Cert.K6.All

/-!
# Step K6.1 under B5: the `(8, 9^3, 6)` codes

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

Steps K6.2 – K6.4 and `no_code_eleven_t6_of_B5` are not formalized yet.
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

end MdsQ9.Chain
