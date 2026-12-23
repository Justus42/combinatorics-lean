# mds-q9 – the MDS conjecture for alphabet size 9, under the hypothesis HP

Lean 4 / Mathlib project (toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, as `bush-excess`).
Building plan: `Justus42/covering-arrays-theory`, `docs/fernziel/LEAN_MDS_Q9_BAUPLAN_OPUS.md`.
Status report of stages 1 and 2: same repository, `docs/fernziel/LEAN_MDS_Q9_STUFE12_OPUS.md`.

**Not a registry entry yet.** `bush-excess` is the running Palomar entry of this repository; this
project is not submitted (stage 6 of the plan). The main theorem `mds_q9` is stated but not yet proved
(`tools/pending-theorems.json`).

## Statements (`Challenge.lean`, imports only Mathlib)

| Theorem | Content | State |
|---|---|---|
| `MdsQ9.mds_q9` | **HP ⇒ E**: under HP, no `(n, 9^k, n − k + 1)` code over 9 symbols with `n ≥ 11`, `k ≥ 2`, `d ≥ 3` | pending (stages 3–5) |
| `MdsQ9.mds_q9_of_length_eleven` | **stage 1**: E follows from the nonexistence of `(11, 9^t, 12 − t)` codes for `t = 4, …, 7` | proved |

**HP** (the only named hypothesis, decision of Justus, 21.12.2026): every 4-MOLS(9), read as a
`(6, 9², 5)` code, has three coordinates whose Latin square is paratopic to one of the 11 planar
squares (Owens–Preece a–k). The 11 squares are a small data list in `Challenge.lean`, fixed by SHA-256
(checked by `tools/compare_statements.py`). HP ⇒ H4 (the 96 species of Egan–Wanless) is the
computation B4, a later chain step (stage 4); the 96 representatives will be proof data, not part of the
statement.

## Further theorems (`Additional.lean`, not in the claim set)

| Theorem | Content | Chain step |
|---|---|---|
| `no_code_eleven_t2` | no `(11, 9², 10)` code (no 9 MOLS(9)) | T2 |
| `no_code_eleven_t3` | no `(11, 9³, 9)` code (Bush), via Theorem D of `bush-excess` | T3 |
| `no_code_eleven_t8` | no `(11, 9⁸, 4)` code (parity after Bespalov) | T8 |
| `no_code_sphere` | no `(k + 2, 9^k, 3)` code for `k ≥ 9` (sphere packing) | `t ≥ 9` |
| `radius_n10k6` | every word of length 10 is within distance 3 of the linear code `n10k6-01` | K7.5 (input) |
| `radius_n10k5_01`, `radius_n10k5_02` | the same with distance 4 for `n10k5-01`, `n10k5-02` | K6.4 (input) |
| `radius_n10k4` | the same with distance 5 for `n10k4-01` | K5.3 (input) |
| `radius_n10k3` | the same with distance 6 for `n10k3-01` | K4.2 (input) |
| `isCode_rep7` | the 11 representatives `Chain.rep7 p` (`n09k2-01 … n09k2-11`) are `(9, 81, 8)` codes | B7 (data) |
| `radius_t3_of_B7` | under B7: every `(10, 9³, 8)` code has covering radius `≤ 6` | K4.1 + K4.2 |
| `no_code_eleven_t4_of_B7` | under B7: no `(11, 9⁴, 8)` code | K4 |
| `isCode_rep6` | the 15 representatives `Chain.rep6 p` (`n08k2-01 … n08k2-15`) are `(8, 81, 7)` codes | B6 (data) |
| `equiv_t3_of_B6` | under B6: every `(9, 9³, 7)` code is equivalent to `Chain.rep3` (`n09k3-01`) | K5.1 |
| `radius_t4_of_B6` | under B6: every `(10, 9⁴, 7)` code has covering radius `≤ 5` | K5.2 + K5.3 |
| `no_code_eleven_t5_of_B6` | under B6: no `(11, 9⁵, 7)` code | K5 |
| `isCode_rep5` | the 56 representatives `Chain.rep5 p` (`n07k2-01 … n07k2-56`) are `(7, 81, 6)` codes | B5 (data) |
| `equiv_t3_6_of_B5` | under B5: every `(8, 9³, 6)` code is equivalent to one of `Chain.rep3_6 q` (`n08k3-01 … 05`) | K6.1 |
| `equiv_t4_6_of_B5` | under B5: every `(9, 9⁴, 6)` code is equivalent to one of `Chain.rep4_6 r` (`n09k4-01 … 03`) | K6.2 |
| `radius_t5_6_of_B5` | under B5: every `(10, 9⁵, 6)` code has covering radius `≤ 4` | count step |
| `no_code_eleven_t6_of_B5` | under B5: no `(11, 9⁶, 6)` code | K6 |
| `isCode_rep3_5` | the 6 representatives `Chain.rep3_5 p` (`n07k3-01 … n07k3-06`) are `(7, 729, 5)` codes | H7 (data) |
| `equiv_t4_5_of_H7` | under H7: every `(8, 9⁴, 5)` code is equivalent to one of `Chain.rep4_5 r` (`n08k4-01 … 06`) | K7.2 |
| `equiv_t5_5_of_H7` | under H7: every `(9, 9⁵, 5)` code is equivalent to one of `Chain.rep5_5 r` (`n09k5-01 … 03`) | K7.3 |
| `radius_t6_5_of_H7` | under H7: every `(10, 9⁶, 5)` code has covering radius `≤ 3` | count step |
| `no_code_eleven_t7_of_H7` | under H7: no `(11, 9⁷, 5)` code | K7 |

B7: every `(9, 9², 8)` code (7 MOLS of order 9) is equivalent to one of the 11 representatives.
B6: every `(8, 9², 7)` code (6 MOLS of order 9) is equivalent to one of the 15 representatives.
B5: every `(7, 9², 6)` code (5 MOLS of order 9) is equivalent to one of the 56 representatives.
The steps K6.3 and K6.4 of the chain are replaced by a count step: if every layer of a
`(n + 1, 9^(t+1), n − t + 1)` code has at most `9^(t+1) − 9^t` words agreeing with each of its
words in at most `t` coordinates, the code has covering radius at most `n − t − 1`
(`MdsQ9/Chain/Count.lean`); each of the three `(9, 9⁴, 6)` codes has exactly 52 488 such words.
H7: every `(7, 9³, 5)` code is equivalent to one of the 6 representatives `n07k3-01 … 06` (the
classification of these codes is not formalized; it is the hypothesis, written out in each
statement). For `t = 7` the count step replaces K7.4 and K7.5: of the three `(9, 9⁵, 5)` codes,
`n09k5-01` has 472 392 = 9⁶ − 9⁵ such words, `n09k5-02` and `n09k5-03` none.

The linear codes are given by check matrices `[A | I_m]` derived from the word lists of the data set
`data/mds_q9` of `covering-arrays-theory` (`GF(9) = Z₃[i]`, symbol `a + 3b ↔ a + b i`).

## Layout

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean`, `Additional.lean`, `Checks.lean` | statements, proofs, further theorems, `#print axioms` |
| `MdsQ9/Defs.lean` | the definitions of `Challenge.lean`, word for word |
| `MdsQ9/Reduction/` | R0 (puncturing, alphabet change, MDS ⇒ OA), sphere packing, T2, T8, `t ≥ 9`, T3 bridge, stage-1 theorem |
| `MdsQ9/Radius/Field.lean`, `Checker.lean` | `GF(9)`, linear codes from check matrices; the covering-radius checker on `Nat` primitives and its correctness proof (`covers`) |
| `MdsQ9/Radius/K*/` | per code: check matrix, packed table, certificate blocks (`decide +kernel`), generated by `tools/gen_radius.py` |
| `MdsQ9/Radius/Main.lean` | the five radius theorems |
| `MdsQ9/Chain/Layer.lean` | layer lemma (shortening, layers of an MDS code, radius ⇒ no extension), invariance under `CodeEquiv` |
| `MdsQ9/Chain/Words.lean`, `Cand.lean`, `Color.lean`, `Iso.lean` | words as numbers; candidate checker (depth first, packed counters), coloring checker (propagation), isomorphism checker, `linCode` of a matrix `[A | I₇]` ⊆ a listed code; each with its correctness proof |
| `MdsQ9/Chain/Reps7.lean`, `Reps7Ok.lean` | the 11 representatives of B7 (generated), and the check that they are codes |
| `MdsQ9/Cert/K4/` | certificates of step K4 (`decide +kernel`), generated by `tools/gen_chain.py` |
| `MdsQ9/Chain/T4.lean` | step K4 under B7; `linCode_K42_eq` (`linCode K42.H 7` = class `n10k3-01`) |
| `MdsQ9/Chain/CandN.lean`, `Cover.lean`, `Step.lean`, `IsoN.lean`, `Layers.lean` | step K5: candidate checker for length `n` and agreement `s` (leaves in 81 buckets); exact-cover search-tree checker; prefixes, OA property, partition into listed layers; isomorphism checker for length `n + 1`, `linCode` of `[A | I_m]`, code equivalence from an embedding; `union_sols`, `layers_iso` |
| `MdsQ9/Chain/Reps6.lean`, `Reps6Ok.lean` | the 15 representatives of B6 and the code `n09k3-01` (generated), and the check that the representatives are codes |
| `MdsQ9/Cert/K5/` | certificates of step K5 (`decide +kernel`), generated by `tools/gen_chain.py`: `C<pp>` candidates of `n08k2-<pp+1>`, `U01`/`U03` union covers, `S0`/`S1` layers and isomorphisms of the two solutions, `C3`, `L3`, `L3s*`, `I3` for K5.2 |
| `MdsQ9/Chain/T5.lean` | step K5 under B6 |
| `MdsQ9/Chain/CandS.lean`, `LayersEquiv.lean` | step K6.1: candidate checker whose candidate list is the list of leaves of its depth-first search (digit 0 first), one theorem per value of the first coordinate; the layer step for general length ending in a code equivalence |
| `MdsQ9/Chain/Reps5.lean`, `Reps5Ok.lean` | the 56 representatives of B5 and the five codes `n08k3-01 … 05` (generated), and the check that the representatives are codes |
| `MdsQ9/Cert/K6/` | certificates of step K6.1 (`decide +kernel`), generated by `tools/gen_chain.py`: `C<pp>` candidates of `n07k2-<pp+1>`, `U<pp>` union covers (subtrees in `U<pp>s<i>` for large trees), `S<pp>_<i>` layers and isomorphism of the solution `i`, `E<pp>` the equivalence per species, `All` all 56 species |
| `MdsQ9/Chain/Closed.lean`, `LayersC.lean` | step K6.2: closed states of the search (the search tree checked in segments between listed states, `ecTo`); union and layer step with closed children, any conflict map and admissibility test (`noHitM` by column masks); column masks and isomorphism checked in parts (`maskChk_of_rows`, `isoL_append_of`) |
| `MdsQ9/Chain/Cand16.lean`, `Count.lean` | the count: candidate checker with 4-bit counters, split by the first three digits; the count step (`radius_of_count`) and the invariance of the number of candidates under `CodeEquiv` |
| `MdsQ9/Chain/Reps46.lean`, `Reps46Ok.lean` | the three codes `n09k4-01 … 03` (generated) and their sizes |
| `MdsQ9/Cert/K62/` | certificates of K6.2 and the count (`decide +kernel`), generated by `tools/gen_chain.py`: `C<q>` candidates of `n08k3-0<q+1>` (branches in `C<q>b<k>`), `U<q>` union cover (masks, search states) with the segments in `U<q>s<i>`, `S<q>_<i>` layers and isomorphism of solution `i` with segments in `S<q>_<i>s<j>`, `E<q>` the equivalence; `N<r>R`, `N<r>_<v>`, `N<r>` the candidates of `n09k4-0<r+1>` (tables, one module per first digit, the count); `All` |
| `MdsQ9/Chain/T6.lean` | step K6 under B5: K6.1, K6.2, count step, no `(11, 9⁶, 6)` code |
| `MdsQ9/Chain/Packed.lean` | packed cover checker (corner of word `v` at bit `4v + 3`, conflict mask over 4-bit counters) with `union_solsP`; measured on K6.2, not yet used by the certificates |
| `MdsQ9/Chain/Slice16.lean` | the 4-bit tables of the count over 59 049 words and the column masks over 104 976 candidates, checked slice by slice (`slice16`, `bitChkRow_append_of`) |
| `MdsQ9/Chain/Forced.lean` | lists packed into numerals (`unpackL`, `recsOf`), block-wise checks (`packChk_append`, `filterBits_append_of`), codes checked by conflict masks (`pairwise_of_confSelf`), the forced union (`prefN_forced`: exactly as many candidates as needed) |
| `MdsQ9/Chain/Reps35.lean`, `Reps45.lean`, `Reps55.lean` (+ `Ok`) | the 6 representatives of H7, the codes `n08k4-01 … 06` and `n09k5-01 … 03` (generated, the larger ones as packed numerals), and their checks |
| `MdsQ9/Cert/K72/`, `K73/`, `K7N/` | certificates of K7.2, K7.3 and the count for `t = 7`, layout as in `K62/` (`K73` splits the candidates by two digits, `K7N` by four: `N<r>_<v>_<kk>`) |
| `MdsQ9/Chain/T7.lean` | step K7 under H7: K7.2, K7.3, count step, no `(11, 9⁷, 5)` code |
| `certs/` | exported certificates (`k4.json`, `k5.json`, `k6a.json`, `k6b.json`, `k7a.json`, `k7b.json`, `k7n.json`) with `MANIFEST.json` (sha256, source commit of `covering-arrays-theory`, export command, exporter sha256) |
| `Can464/` | 11 files copied unchanged from `../bush-excess/Can464` (Theorem D and its dependencies); SHA-256 in `tools/bush-excess-source.sha256` |
| `tools/compare_statements.py` | text checks of the statement file (with `--self-test`) |
| `tools/gen_radius.py` | deterministic generator of `MdsQ9/Radius/K*/` (needs numpy); `--check` compares byte for byte (CI) |
| `tools/import_certs.py` | imports `certs/*.json` from a commit of `covering-arrays-theory` and checks the sha256; `--check` (CI) checks `certs/` against `MANIFEST.json` |
| `tools/gen_chain.py` | deterministic generator of `MdsQ9/Chain/Reps7.lean`, `Reps6.lean`, `Reps5.lean`, `Reps46.lean`, `Reps35.lean`, `Reps45.lean`, `Reps55.lean` and `MdsQ9/Cert/` (standard library only); simulates every checker first; `--check` compares byte for byte (CI) |
| `tools/pending-theorems.json` | stated but not yet proved theorems (CI admits their `sorry` in `Challenge.lean` only) |

## Third-party code

`Can464/DSmallFurediSane.lean` contains Rob Gardiner's Lean proof of Füredi's theorem (Sane's
argument), from `renidrag/covering`, commit `5f6e50d699824ff72233d38e6250fb71915a5be6`, MIT licence;
the file carries the original notice. It is copied here unchanged from `bush-excess`.

## Building

```
lake exe cache get && lake build
```

## CI

The workflow `.github/workflows/lean.yml` builds this project in several jobs of one run: a base job,
one job per shard, and a closing job. The closing job unpacks all partial builds of the run, builds
the closing group, runs `lake build --no-build` on the whole project (fails if any module would have
to be rebuilt) and then every gate on the full state. The shards are listed in
`.github/lean-shards.json`; the groups follow from the imports (`scripts/lean-ci-plan.py`):

* a shard is a list of `fnmatch` patterns on module names (e.g. `MdsQ9.Cert.K6.[CUSE]0[0-9]*`) and
  optionally `"timeout"` (minutes, default 90, at most 240) for its job;
* the base job builds every module that shard modules import and that lies in no shard; it is
  always built fresh;
* the closing job builds the rest (`Challenge`, `Solution`, `Additional`, `Checks`, the `All` and
  `T<n>` modules); it fails if it has to build a module of the base or of a shard.

**Cache of a shard.** Each shard job starts from its own cache of an earlier run (`actions/cache`,
key: hash of the shard sources and of the sources it imports, the toolchain, `lake-manifest.json`,
`lakefile.toml` and `scripts/lean-ci-plan.py`; an older entry of the same shard is the fallback).
Lake rebuilds every module whose inputs changed; an unchanged shard builds nothing. The closing job
does not trust the cache: `lake build --no-build` checks every module against the sources.

**Fresh run.** Started with the input `fresh: true`, the workflow ignores every shard cache and
builds everything from the sources (the Mathlib cache of `lake exe cache get` is used as always).
**A green fresh run on the submitted commit is required before every Palomar submission.**

**Adding a shard** (e.g. stage 5, K7 by species): add one entry
`{"name": "k7-a", "modules": ["MdsQ9.Cert.K7.[CUSE]0[0-9]*"]}` to the list of `mds-q9` in
`.github/lean-shards.json`; nothing else changes. Before pushing, run

```
python3 scripts/lean-ci-plan.py summary [old build.txt]
```

It fails if a pattern matches no module, if a module lies in two shards, if a shard module imports a
module of another shard, or if a module the shards need imports a shard (then that module and the
shard belong into the base, as K4 and the radius modules today: `Chain.Step` imports `Chain.T4`,
which imports all of K4 and, via `Radius.Main`, all radius modules). With an old `build.txt` it
prints the summed module time per group; one job (4 cores) builds about four module-minutes per
minute.

Stage 5, part 1 added nine shards: `k72-a`, `k72-b`, `k72-c` and `k73-a`, `k73-b`, `k73-c` (K7.2 and
K7.3 by species, as K6; `k73-b` is the species `n08k4-02` with the union over 104 976 candidates,
fresh 64 min, time limit 120 min) and
`k7n-0`, `k7n-1`, `k7n-2` (the count step of `t = 7`, one shard per class).
