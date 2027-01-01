# diagonal-excess

Lean 4 formalization of entry D ("Covering arrays on the diagonal `k = t + 2`: excess of order
`q^(t−1)`"), stage 1 (D1–D5), of the build plan
`docs/fernziel/EINREICHUNG_CA_SCHRANKEN_BAUPLAN_OPUS.md` (§§1.2, 3.1) in the repository
[`Justus42/covering-arrays-theory`](https://github.com/Justus42/covering-arrays-theory).
Not peer reviewed; produced with AI systems (see the README at the repository root). Not
submitted to Palomar.

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`. Every `.lean` file uses the module system.

## One entry candidate

| Statement file | Proof binding | Comparator | Metadata |
|---|---|---|---|
| `Challenge.lean` | `Solution.lean` | `comparator.json` | `formalization.yaml` |

`Challenge.lean` imports only Mathlib (154 lines). Its nine theorems:

| Part | Theorem | Statement | Proof |
|---|---|---|---|
| D1 | `b2_bound` | Satz B2: `q · lhsB2(N − q^t) ≥ dB2` for every `CA(N; t, t + 2, q)`, `t ≥ q ≥ 2` | copied (`Can464/B2Chain.lean`) |
| D1 | `lhsB2_strictMonoOn` | the left side of B2 is strictly increasing on `x ≥ 0` | copied (`Can464/Solution.lean`) |
| D2 | `excess_ge_fB2` | `(N − q^t)/q^t ≥ f_q(t) = (q − 1)(t + 1 − q)/(q C(t + 1, 2) + t + 1 − q)` | new (`DiagonalExcess/Closed.lean`) |
| D2 | `fB2_le_max` | `f_q(t) ≤ (q − 1)/(2q² − q + 1)` for `t ≥ q ≥ 2` | new |
| D2 | `fB2_at_max` | equality at `t = 2q − 2` and `t = 2q − 1` | new |
| D3 | `lower_bound` | (L1): `(2q² − q + 1)(N − q^t) ≥ (q − 1) q^t` for `CA(N; t, t + r, q)`, `r ≥ 2`, `t ≥ 2q − 2` | copied (`Can464/R3OrderChain.lean`) |
| D4 | `excess_ge_middle` | Nr. 313, first part: `(N − q^t)/q^t ≥ (t − q + 1)/(3q²)` for `q ≥ 3`, `q ≤ t ≤ 2q − 2` | new (from D2) |
| D5 | `upper_bound` | (L2): a `CA(N; t, t + r, q)` for `q = s + 1`, `s = |K|`, with `N s^(Dn) + q^n ∏ (s^D − s^j) ≤ q^n s^(Dn)` | copied (`R3OrderChain`, `RangBruecke`, `RangAllgemein`) |
| D5 | `upper_bound_explicit` | (L3): `N − q^t ≤ q^t((1 + 1/s)^r s/(s − 1) − 1)` | copied |

`Additional.lean` (not in the claim set): the comparison cells `CAN(4,6,4) ≥ 278`,
`CAN(5,7,4) ≥ 1128`, `CAN(5,7,5) ≥ 3295`, `CAN(6,8,6) ≥ 48501` from the exact form of B2
(`decide +kernel`).

## Files

* `Challenge.lean`, `Solution.lean`, `Additional.lean`, `Checks.lean`: statement file, binding,
  further theorems, axiom prints (CI axiom gate).
* `DiagonalExcess/Defs.lean`: the definitions of `Challenge.lean`, word for word.
* `DiagonalExcess/Closed.lean`: D2 and the arithmetic of D4 (new).
* `DiagonalExcess/Main.lean`: the proofs `*_proof` of the nine theorems; checks with `Iff.rfl`/`rfl`
  that `IsCoveringArray`, `lhsB2`, `dB2` are those of the copied sources.
* `DiagonalExcess/Cells.lean`: the comparison cells.
* `Can464/`: copied from [`Justus42/open-conjecture-targets`](https://github.com/Justus42/open-conjecture-targets),
  `ziele/can-464/lean/Can464/`, commit `0a3bfa5f1ec0f34bf03d36ab25c2ce988b2038c8`, same toolchain
  and Mathlib. No project imports another (README at the root); this is a copy.
  * unchanged (SHA-256 in `tools/can464-source.sha256`, checked by CI): `B2Chain.lean`,
    `R3OrderChallenge.lean`, `R3OrderChain.lean`, `RangAllgemein.lean`, `RangBruecke.lean`;
  * shortened, module names kept so that the unchanged files build:
    `Can464/Challenge.lean` (source SHA-256 `2ba467f94b86fe5f1af500edf4aa11f081e8cc459d0323d6c01d6a2015cdc3f0`)
    keeps only the definitions `IsCoveringArray`, `lhsB2`, `dB2` and drops the six theorems with
    `sorry`; `Can464/Solution.lean` (source SHA-256 `6b5e426d8510d7f8fa6fce608c53bb43b949c774248cd586245452790a7851c3`)
    drops the six `example`s that compared its theorems with those dropped statements. Both files
    say so in their header; nothing else is changed. `tools/compare_statements.py` checks that
    the three kept definitions have the same text as in `Challenge.lean`.
* `tools/compare_statements.py` (with `--self-test`), `tools/pending-theorems.json` (empty),
  `tools/can464-source.sha256`.

## Build and checks

`lake exe cache get && lake build` (locally about 1 min after the Mathlib cache; the copied
`B2Chain.lean` takes the longest, about 13 s). CI: `.github/workflows/lean.yml`, no shards. Palomar
preflight: `.github/workflows/palomar-preflight.yml` with input `entry: diagonal-excess`
(predictive only, no submission).

## Not in this stage

* D6, the corner bound (6) of Nr. 315 (stage 2 of the build plan).
* The K3D-weighted part of Nr. 313; asymptotic statements; the cells 293 / 3430 / 49942.
