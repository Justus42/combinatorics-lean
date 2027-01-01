# combinatorics-lean

Lean 4 / Mathlib formalizations in combinatorics by Justus Jeserigk
(ORCID [0000-0002-4796-075X](https://orcid.org/0000-0002-4796-075X)).

Each project is a self-contained Lake project in its own folder, with its own toolchain,
statement file (Palomar Challenge), comparator configuration and `formalization.yaml`.
Later projects are added as further folders; no project imports another.

| Folder | Content | Toolchain |
|---|---|---|
| [`bush-excess/`](bush-excess/README.md) | A quantitative strengthening of Bush's bound for strength-three covering arrays: Lemma 1, Theorem A, Corollary B (part A) and Theorem D (part D), one registry entry of six theorems | Lean v4.35.0, Mathlib v4.35.0 |
| [`diagonal-excess/`](diagonal-excess/README.md) | Covering arrays on the diagonal `k = t + 2`: Satz B2 and its closed form `f_q(t)` with maximum `(q − 1)/(2q² − q + 1)`, the lower bound `(2q² − q + 1)(N − q^t) ≥ (q − 1)q^t` for `t ≥ 2q − 2`, the window bound `(t − q + 1)/(3q²)` for `q ≤ t ≤ 2q − 2`, and the upper bounds for `q = s + 1` (entry D, stage 1, nine theorems): proved (axioms `propext`, `Classical.choice`, `Quot.sound`), not a registry entry; B2 and (L1)–(L3) copied from `open-conjecture-targets` | Lean v4.35.0, Mathlib v4.35.0 |
| [`mds-q9/`](mds-q9/README.md) | The MDS conjecture for alphabet size 9 under the hypothesis HP (every 4-MOLS(9) contains a planar Latin square): under construction, not a registry entry; stage 1 (reduction to the length-11 cases `t = 4, …, 7`) and stage 2 (covering radii of the five linear codes of length 10) proved | Lean v4.35.0, Mathlib v4.35.0 |
| [`laguerre-arcs/`](laguerre-arcs/README.md) | Satz K: no `(q + 1)`-arc in a Laguerre plane of odd order `q ≥ 7`, both for Laguerre planes as orthogonal arrays of strength 3 and index 1 on `q + 1` columns and for finite Laguerre planes in the standard axiomatic sense (L1)–(L4), and as corollaries no orthogonal array of strength 4 and index 1 with `q + 2` columns (equivalently, in MDS-code form, no `(q + 2, q⁴, q − 1)_q` code) for odd `q ≥ 7`, at most `q + t - 3` columns for strength `t ≥ 4`: proved (all five statements, axioms `propext`, `Classical.choice`, `Quot.sound`), not a registry entry | Lean v4.35.0, Mathlib v4.35.0 |

## Declaration of AI use and verification

The mathematical content (problem analysis, proofs, computations, the Lean formalization and
the text) was produced by AI systems: Claude (Anthropic, including Claude Code for the Lean
work), ChatGPT (OpenAI) and Gemini (Google). The author is not a mathematician and has not
checked the proofs himself. He chose the problems, directed and coordinated the systems, decided
which results to pursue and to publish, and takes responsibility for the publication.

Because no human expert has checked the work, it rests on these safeguards:

1. The main results are machine-checked in Lean 4 with Mathlib, using only the standard axioms
   `propext`, `Classical.choice` and `Quot.sound`; the CI of this repository fails on any other
   axiom, on `sorry` outside the statement files and on `native_decide`.
2. The formal statements were compared line by line with the statements of the manuscript;
   `tools/compare_statements.py` checks mechanically that each statement file repeats the
   definitions word for word and that each statement equals its source.
3. Every prose proof was written by one AI system and read by another; the manuscript was read
   twice by a further system acting as referee.
4. The literature and priority comparison was carried out by two AI systems and checked against
   the original sources where these were accessible.

These measures reduce, but do not replace, review by an expert. Nothing here has been peer
reviewed. Corrections are welcome.

## Licence

Apache License 2.0 (`LICENSE`), copyright 2026 Justus Jeserigk, except for third-party code
named below, which keeps its own licence.

### Third-party code

* `bush-excess/Can464/DSmallFurediSane.lean`: Lean proof of Füredi's theorem (Sane's argument)
  by Rob Gardiner, from [`renidrag/covering`](https://github.com/renidrag/covering/tree/5f6e50d699824ff72233d38e6250fb71915a5be6),
  commit `5f6e50d699824ff72233d38e6250fb71915a5be6`, MIT licence. The file carries the original
  copyright and permission notice and lists every change.
* `bush-excess/BushExcess/GardinerParity.lean`: Lean proof of Gardiner's odd-secant parity bound
  (`parity_bound`) by Rob Gardiner, from the same repository and commit, MIT licence. The file
  carries the original copyright and permission notice and lists every change.

## Building and checks

Builds run in GitHub Actions:

* `.github/workflows/lean.yml` (`Lean build`), on pushes to `main`, on pull requests against `main`
  and on manual start: source rules for every `.lean` file
  (`scripts/check-lean-sources.py`), statement comparison, `lake build`, axiom gate, sorry gate,
  full build log with SHA-256. The input `negative_control` adds a file with an own axiom and a
  `sorry`; the gates must then fail. Large projects are built in several jobs of one run (base,
  shards from `.github/lean-shards.json` with a cache per shard, closing job with
  `lake build --no-build` on the whole project and all gates); the input `fresh` ignores every
  cache and must be green before a Palomar submission. See `mds-q9/README.md`, section "CI".
* `.github/workflows/palomar-preflight.yml` (`Palomar preflight`): Palomar's own reusable verifier
  at the pinned PalomarSubmission commit `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, profile
  `palomar-standard-v1`; the input `entry` selects `bush-excess` (default, the registered entry)
  or `diagonal-excess` (`<project>/comparator.json`, `<project>/formalization.yaml`). A job
  `report` prints the mechanical report into the log. Predictive only; it is not a registry
  submission.

Locally, in a project folder: `lake exe cache get && lake build`.
