# bush-excess

Lean 4 formalization of the main results of

> J. Jeserigk, *A quantitative strengthening of Bush's bound for strength-three covering arrays*,
> manuscript `docs/manuskript/r1_manuskript.tex` in the repository
> [`Justus42/covering-arrays-theory`](https://github.com/Justus42/covering-arrays-theory)
> (commit `1394efa`, SHA-256 `c44e97f14ac862b684fbc8f22ca636f56faf8ffdda3c909ea64963e1bb78cefb`).
> Not peer reviewed; produced with AI systems (see the repository README).

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`. Every `.lean` file uses the module system.

## One registry entry

One project, one manuscript, one registry entry:

| Statement file | Proof binding | Comparator | Metadata |
|---|---|---|---|
| `Challenge.lean` | `Solution.lean` | `comparator.json` | `formalization.yaml` |

The six registered theorems come in two parts. **Part A** (Lemma 1, Theorem A, Corollary B) is the
main contribution of the manuscript. **Part D** is Theorem D. What is new there is the statement:
after our documented, non-exhaustive search it is the first lower bound linear in `q`,
`Δ_q ≥ D(q) ≥ (3q − 1)/2` for all odd `q ≥ 3`, against the constant bound 12 of Theorem 8.1 of
Colbourn–Kéri–Rivas Soriano–Schlage-Puchta (odd `q ≥ 11`). The proof is a short combination: it
inserts Gardiner's Lemma 2 into the counting argument of the proof of that Theorem 8.1, with
Füredi's theorem; see "Relation to Gardiner's Lean code" below. Formalized is `Δ_q ≥ D(q)`;
`D(q) ≥ (3q − 1)/2` is proved in the manuscript, not in Lean. Palomar admits one origin per entry:
the entry is declared original (the manuscript as `original-proof`), and
Colbourn–Kéri–Rivas Soriano–Schlage-Puchta and Gardiner are listed with relationship `other` and a
note describing their substantive use.

Three further theorems are formalized in this repository, but not included in the registered
claim set: `triples_lemma`, `triples_parity_bound` (both Lemma 2) and `theoremD_no_plane` (the
supplement of Theorem D). They are in `Additional.lean`; CI prints and checks their axioms, but
they are not in `Challenge.lean` or `comparator.json`, so Palomar's comparator does not compare
them.

## Theorem names

The theorems carry English names in the namespace `BushExcess`. The table maps them to
the manuscript and to the source declarations in `Can464/` (copied from the folder
`ziele/can-464/lean/Can464` of `Justus42/open-conjecture-targets`, where the proofs were developed).

| Lean (`BushExcess.…`) | Manuscript | Source proposition (`Can464.…`) | Source proof (`Can464.…`) |
|---|---|---|---|
| `parity_lemma` | Lemma 1 (Parity and coupling), parity part, `lem:parity` | `K3Coupling.ParityLemma` | `K3Coupling.parityLemma` |
| `coupling_bound` | Lemma 1, coupling inequality | `K3Coupling.CouplingBound` | `K3Coupling.couplingBound` |
| `theoremA_finite` | Theorem A, finite part (odd `q ≥ 81`) | `K4Rest.K4FinBound81` | `K4Rest.k4FinBound81` |
| `theoremA_limit` | Theorem A, limit part `eq:limit`, root-free | `K4Rest.K4LimitBound` | `K4Rest.k4LimitBound` |
| `corollaryB` | Corollary B (higher strength) | `K4Rest.K4Corollary` | `K4Rest.k4Corollary` |
| `theoremD` | Theorem D, `eq:D` | `DSmall.SatzDUnconditional` | `DSmall.satzDUnconditional` |

Formalized in this repository, but not included in the registered claim set (`Additional.lean`):

| Lean (`BushExcess.…`) | Manuscript | Source proposition (`Can464.…`) | Source proof |
|---|---|---|---|
| `triples_lemma` | Lemma 2 (Gardiner), `lem:triples` | `DSmall.TriplesLemma` | `Can464.DSmall.triplesLemma` |
| `triples_parity_bound` | Lemma 2 (Gardiner), strengthened form `q² − 1 ≤ (4q − 2)T(X)` | none | `BushExcess.TriplesParity.triplesParityBound` (Gardiner's `parity_bound`) |
| `theoremD_no_plane` | Theorem D, supplement (no projective plane) | `DSmall.SatzDNoPlaneUnconditional` | `Can464.DSmall.satzDNoPlaneUnconditional` |

## Files

* `BushExcess/Defs.lean`: every definition used in the statements, once (namespace `BushExcess`).
* `BushExcess/GardinerParity.lean`: Gardiner's `parity_bound` with the declarations it needs, copied
  verbatim from `renidrag/covering` (commit `5f6e50d`, MIT licence, notice and change list in the
  file); `BushExcess/TriplesParity.lean`: bridge to the statement `triples_parity_bound`.
* `Challenge.lean`: the statement file; it imports only Mathlib and repeats the definitions word
  for word from `BushExcess/Defs.lean`; each theorem is `sorry`.
* `Solution.lean`: the same six theorems, each proved by the source proof in `Can464/`; the
  definitions of `BushExcess` and `Can464` unfold to the same terms.
* `Additional.lean`: the three theorems formalized in this repository, but not included in the
  registered claim set. `triples_parity_bound` is proved by Gardiner's `parity_bound`
  (`BushExcess/GardinerParity.lean`) through the bridge `BushExcess/TriplesParity.lean`; the
  other two by source proofs in `Can464/`.
* `Checks.lean`: `#print axioms` of all nine theorems (six registered, three additional; the CI
  axiom gate expects exactly as many results as `#print axioms` lines here and checks that every
  theorem of `comparator.json` is among them), the reverse bindings (each source
  proposition from the `BushExcess` theorem) and a definitional equality (`Iff.rfl`/`rfl`) for
  every definition against its `Can464` copy.
* `Can464/`: the 23 proof files copied from `open-conjecture-targets`. 22 are byte-identical
  (`tools/can464-source.sha256`); `K3CouplingChain.lean` differs only by the removed import
  `Can464.Challenge` and the removed unused lemma `isCoveringArray_iff`. The `Can464/*Challenge.lean`
  files there are internal definition files of the development, not Palomar statement files.
  Paths such as `versuche/…` in their comments refer to `ziele/can-464/` of that repository.
* `tools/compare_statements.py`: checks that the statement file repeats `BushExcess/Defs.lean`
  word for word, that each statement equals its source proposition in `Can464/` (whitespace
  normalized), that `Solution.lean` states the same as `Challenge.lean`, that `comparator.json`
  names the same theorems in the same order, and that the statement file imports only Mathlib;
  for `Additional.lean`, that it has exactly its three theorems, compares two of them with their
  source propositions, and that none of them is in `Challenge.lean` or `comparator.json`.
  `--self-test` alters the files in memory and must detect each alteration.

## Differences from the manuscript's wording

* Rows are a function `A : Fin N → Fin k → Fin q`: repeated rows are allowed, `N` counts indices.
* Inequalities with a division are multiplied out (`4q` in Lemma 1); bounds on `N − q^t` are in `ℚ`.
* Theorem A's finite part is `q³ < 9 (N − q³)²`; the manuscript's `N − q³ > q^{3/2}/3` follows
  since `N ≥ q³` (not formalized separately). Corollary B likewise.
* Theorem A's limit part is a root-free inequality, not the `liminf` statement itself.
* Theorem D is `q³ + D(q) ≤ N` in `ℕ`; the remark `D(q) ≥ (3q − 1)/2` is not formalized.
* Not registered (`Additional.lean`): Theorem D's supplement is proved for `q ≥ 2`, the
  manuscript states odd `q ≥ 3`; Lemma 2 is formalized in Gardiner's strengthened form
  q² − 1 ≤ (4q − 2)T(X) and the bound T(X) ≥ ⌈q/4⌉; the inequality o ≤ 4T(X), used only in the
  prose remark on q = 7, is not formalized.

## Relation to Gardiner's Lean code

Rob Gardiner has formalized both forms of Lemma 2 in
[`renidrag/covering`](https://github.com/renidrag/covering/tree/5f6e50d699824ff72233d38e6250fb71915a5be6),
commit `5f6e50d699824ff72233d38e6250fb71915a5be6`, file
`lean/CoveringDesigns/ProjectiveLinkBounds/Parity.lean`: `parity_bound`
(`q² − 1 ≤ (4q − 2) · #collinear triples`) and `collinear_lower_bound`
(`⌈q/4⌉ ≤ #collinear triples`), for a projective plane of odd order `q ≥ 3`.

* Füredi's theorem (used for Theorem D) is Gardiner's `furedi_sane_deletion`
  (`lean/CoveringDesigns/ProjectiveLinkBounds/Deletion.lean`, same commit), copied into
  `Can464/DSmallFurediSane.lean`. This is the only Lean code of Gardiner used by the registered
  theorems; the proof of Theorem D uses Lemma 2 in the form `T(X) ≥ ⌈q/4⌉`, proved in `Can464/`.
* Not registered: `triples_lemma` is an alternative Lean proof of the statement of
  `collinear_lower_bound` (through the parity lemma of part A); it is not a new result.
  `triples_parity_bound` reuses Gardiner's proof of `parity_bound`, copied verbatim
  (MIT licence) into `BushExcess/GardinerParity.lean`.

## What has been checked, and how

Three separate checks, each with its own scope:

1. **Kernel check.** Every proof builds in GitHub Actions from a fresh checkout with Lean 4.35.0
   and Mathlib v4.35.0; `#print axioms` names only `propext`, `Classical.choice`, `Quot.sound`;
   `sorry` occurs only in the statement file (workflow `Lean build`). This covers the three
   theorems of `Additional.lean` too. This says that the Lean
   theorems are proved, not that they state what the manuscript says.
2. **Statement fidelity.** The formal statements were compared line by line with the manuscript
   (and, where one exists, with the source statement in `Can464/`) by a separate AI reviewer
   session that did not write the proofs: review record `pruefvermerke/palomar-r1-pruefer.md` in
   `ziele/can-464/` of `Justus42/open-conjecture-targets`.
3. **Priority.** A documented, non-exhaustive literature search by AI systems. It is not a
   priority claim checked by a human expert.

## Build

```
lake exe cache get
lake build
python3 tools/compare_statements.py && python3 tools/compare_statements.py --self-test
sha256sum -c tools/can464-source.sha256
```
