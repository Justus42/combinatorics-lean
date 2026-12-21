/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Radius.K75.All
public import MdsQ9.Radius.K64a.All
public import MdsQ9.Radius.K64b.All
public import MdsQ9.Radius.K53.All
public import MdsQ9.Radius.K42.All

/-!
# Covering radii of the five linear codes of length 10 (stage 2: K7.5, K6.4, K5.3, K4.2)

For each linear class of the data set `data/mds_q9` of covering-arrays-theory (check matrix
`[A | I_m]` derived from its word list, `m = 10 - k`): every word of `Fin 10 → Fin 9` is within
Hamming distance `m - 1` of the code. Proof: `MdsQ9.covers` (`MdsQ9/Radius/Checker.lean`) with the
generated table and certificate of `MdsQ9/Radius/<K>/` (`tools/gen_radius.py`).
-/

@[expose] public section

namespace MdsQ9.Radius

/-- **K7.5** (`n10k6-01`, `m = 4`): covering radius `≤ 3`. -/
theorem radius_n10k6 :
  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode
      [[2, 1, 4, 1, 5, 7, 1, 0, 0, 0],
       [8, 2, 2, 5, 2, 4, 0, 1, 0, 0],
       [8, 6, 1, 2, 5, 1, 0, 0, 1, 0],
       [7, 3, 8, 7, 4, 1, 0, 0, 0, 1]]
      4, hammingDist x c ≤ 3 :=
  covers K75.T 32 K75.H 4 3 rfl (by norm_num) K75.hT K75.hId K75.cov

/-- **K6.4** (`n10k5-01`, `m = 5`): covering radius `≤ 4`. -/
theorem radius_n10k5_01 :
  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode
      [[2, 2, 2, 1, 1, 1, 0, 0, 0, 0],
       [3, 8, 2, 7, 3, 0, 1, 0, 0, 0],
       [5, 6, 2, 6, 4, 0, 0, 1, 0, 0],
       [3, 6, 1, 8, 5, 0, 0, 0, 1, 0],
       [4, 7, 1, 6, 3, 0, 0, 0, 0, 1]]
      5, hammingDist x c ≤ 4 :=
  covers K64a.T 40 K64a.H 5 4 rfl (by norm_num) K64a.hT K64a.hId K64a.cov

/-- **K6.4** (`n10k5-02`, `m = 5`): covering radius `≤ 4`. -/
theorem radius_n10k5_02 :
  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode
      [[2, 2, 2, 1, 1, 1, 0, 0, 0, 0],
       [7, 4, 2, 3, 7, 0, 1, 0, 0, 0],
       [6, 5, 2, 5, 8, 0, 0, 1, 0, 0],
       [7, 5, 1, 4, 6, 0, 0, 0, 1, 0],
       [8, 3, 1, 5, 7, 0, 0, 0, 0, 1]]
      5, hammingDist x c ≤ 4 :=
  covers K64b.T 40 K64b.H 5 4 rfl (by norm_num) K64b.hT K64b.hId K64b.cov

/-- **K5.3** (`n10k4-01`, `m = 6`): covering radius `≤ 5`. -/
theorem radius_n10k4 :
  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode
      [[2, 2, 2, 2, 1, 0, 0, 0, 0, 0],
       [2, 1, 6, 8, 0, 1, 0, 0, 0, 0],
       [2, 6, 4, 7, 0, 0, 1, 0, 0, 0],
       [2, 8, 7, 4, 0, 0, 0, 1, 0, 0],
       [2, 7, 5, 3, 0, 0, 0, 0, 1, 0],
       [2, 4, 3, 5, 0, 0, 0, 0, 0, 1]]
      6, hammingDist x c ≤ 5 :=
  covers K53.T 48 K53.H 6 5 rfl (by norm_num) K53.hT K53.hId K53.cov

/-- **K4.2** (`n10k3-01`, `m = 7`): covering radius `≤ 6`. -/
theorem radius_n10k3 :
  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode
      [[2, 2, 2, 1, 0, 0, 0, 0, 0, 0],
       [2, 1, 6, 0, 1, 0, 0, 0, 0, 0],
       [2, 6, 4, 0, 0, 1, 0, 0, 0, 0],
       [2, 8, 7, 0, 0, 0, 1, 0, 0, 0],
       [2, 7, 5, 0, 0, 0, 0, 1, 0, 0],
       [2, 5, 1, 0, 0, 0, 0, 0, 1, 0],
       [2, 4, 3, 0, 0, 0, 0, 0, 0, 1]]
      7, hammingDist x c ≤ 6 :=
  covers K42.T 56 K42.H 7 6 rfl (by norm_num) K42.hT K42.hId K42.cov

end MdsQ9.Radius
