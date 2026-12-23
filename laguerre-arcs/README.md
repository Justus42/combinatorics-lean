# laguerre-arcs – no `(q + 1)`-arcs in Laguerre planes of odd order `q ≥ 7` (Theorem K, German: Satz K)

Lean 4 / Mathlib project (toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, the same toolchain as the
other projects of this repository, `bush-excess` and `mds-q9`, which are independent of this one).
The source documents named below are in German. Source: `Justus42/covering-arrays-theory`, `docs/fernziel/T4_X_EBENE_FABLE.md`
(Satz K, §§1–4) and the read-through `docs/fernziel/T4_GEGENLESE_SATZ_K_DOT.md`, which writes out
every count used below. Status reports: same repository, `docs/fernziel/LEAN_SATZ_K_OPUS.md`.

**Registry entry candidate** (`project_path` `laguerre-arcs`, metadata in `formalization.yaml`,
claim set in `comparator.json`); `bush-excess` is the registered entry of this repository. The proof
uses no computation on concrete objects: it holds for every odd `q`.

## Statements (`Challenge.lean`, imports only Mathlib)

A Laguerre plane of order `q` in index-1 form is an orthogonal array `L : Finset (Fin (q + 1) →
Fin q)` of strength 3 and index 1 (`IsOA 3 L`): generators are the columns, points the pairs
`(j, a)`, circles the words. A `(q + 1)`-arc is a word `K` that agrees with every word of `L` in at
most three coordinates (`IsArc L K`).

A Laguerre plane in the axiomatic sense (`LaguerrePlane Point`, the standard definition of Benz,
*Vorlesungen über Geometrie der Algebren*, 1973, and Steinke, *Topological circle geometries*,
Handbook of Incidence Geometry, 1995) has points of an arbitrary type, circles as sets of points and
a parallelism `Par` (an equivalence relation; its classes are the generators) with the axioms
(L1) three pairwise non-parallel points lie on exactly one circle, (L2) touching (through a point
`r ∉ c` not parallel to `p ∈ c` there is exactly one circle `d` with `c ∩ d = {p}`), (L3) every
circle meets every generator in exactly one point, (L4) some circle has at least three points and
some point is not on it. It is finite of order `q` (`IsFiniteOfOrder q`) if it has finitely many
generators and every generator has `q` points; a `k`-arc (`LaguerrePlane.IsArc k A`) is a set of
`k` pairwise non-parallel points with at most three on every circle.

| Theorem | Content | State |
|---|---|---|
| `LaguerreArcs.no_arc` | **Satz K**: `q` odd, `IsOA 3 L`, `IsArc L K` ⇒ `q ≤ 5` | proved |
| `LaguerreArcs.no_oa_four` | odd `q ≥ 7`: no `IsOA 4 C` for `C : Finset (Fin (q + 2) → Fin q)` | proved |
| `LaguerreArcs.oa_length_le` | odd `q ≥ 7`, `IsOA t C`, `t ≥ 4` ⇒ `n ≤ q + t - 3` | proved |
| `LaguerreArcs.no_arc_laguerrePlane` | **Satz K, axiomatic**: `L : LaguerrePlane Point` finite of odd order `q` with a `(q + 1)`-arc ⇒ `q ≤ 5` | proved |
| `LaguerreArcs.no_mds_code` | **MDS form**: odd `q ≥ 7`: no `C : Finset (Fin (q + 2) → Fin q)` with `C.card = q ^ 4` and `hammingDist u v ≥ q - 1` for distinct `u, v ∈ C` | proved |

All five are proved in `Solution.lean` (statements word for word those of `Challenge.lean`);
axioms `propext`, `Classical.choice`, `Quot.sound` (`Checks.lean`). `comparator.json` names the
five theorems and no definitions (`definition_names` is empty, as for `bush-excess`): Palomar's
comparator compares the definitions used by the statements by their bodies anyway, whereas a name
in `definition_names` would be a deliberate hole whose body may differ.

**Axioms used by the translation.** `no_arc_laguerrePlane` uses of the axioms only (L1), (L3) and
that parallelism is an equivalence relation, and of the order only that every generator has `q`
points. (L2), (L4) and the finiteness of the set of generators are not needed; they stay in the
definition so that it is the standard one. Nor is the number `q + 1` of generators counted: only
the `q + 1` generators through the points of the arc are used.

The statements are fixed in `tools/compare_statements.py`. The reductions of the two corollaries
to Satz K are proved in `LaguerreArcs/Corollary.lean` (`no_oa_four_of_no_arc`,
`oa_length_le_of_no_arc`): the layer `w (last) = 0` of a strength-4 array is a Laguerre plane and a
word with `w (last) = 1` is a `(q + 1)`-arc of it; for `t > 4` fix one column at a time, then delete
surplus columns.

The two translations: `LaguerreArcs/Axiomatic.lean` numbers the points `k 0, …, k q` of the arc and,
on the generator through `k i`, the `q` points by `Fin q`; the word of a circle lists the numbers
of its points on these generators. The words form an orthogonal array of strength 3 and index 1
(three letters name three pairwise non-parallel points, (L1)), and the word of the arc agrees with
the word of a circle `c` exactly in the columns `i` with `k i ∈ c`. `LaguerreArcs/Mds.lean`: in a
code of length `q + 2` with minimum distance `≥ q - 1` two words agree in at most 3 coordinates, so
restriction to any 4 coordinates is injective, and with `q ^ 4` words bijective (`IsOA 4`).

## Sanity and plausibility checks (`Additional.lean`)

| Theorem | Content |
|---|---|
| `sanity_three` | the layer `{w : Fin 4 → Fin 3 | Σ wᵢ = 0}` is a Laguerre plane of order 3 and `(1, 0, 0, 0)` a 4-arc of it |
| `sanity_oa_four_three` | `{w : Fin 5 → Fin 3 | Σ wᵢ = 0}` is an orthogonal array of strength 4 and index 1 with `q + 2 = 5` columns |
| `sanity_seven_laguerre` | the doubly extended Reed–Solomon code of dimension 3 over `ZMod 7` (polynomials of degree `≤ 2` at `0, …, 6`, coefficient of `X²` at column 7) is an orthogonal array of strength 3 and index 1 on `q + 1 = 8` columns: a Laguerre plane of order 7 |
| `sanity_seven_oa_four` | the same with dimension 4 (degree `≤ 3`): an orthogonal array of strength 4 and index 1 with `q + 1 = 8` columns |
| `sanity_three_laguerrePlane` | there is a finite Laguerre plane of order 3 in the axiomatic sense (`LaguerrePlane`) with a 4-arc |
| `sanity_seven_laguerrePlane` | there is a finite Laguerre plane of order 7 in the axiomatic sense |

So the hypotheses of `no_arc` and of `no_arc_laguerrePlane` are satisfiable for `q = 3` (the
conclusion `3 ≤ 5` holds), and `no_oa_four` would be false for `q = 3`. For `q = 7` the bound of
`no_oa_four` is sharp: `q + 1 = 8` columns are attained at strength 4. The case `q = 5` (no
`(7, 5⁴, 4)_5` code) is known from the literature and not part of this project.

The Reed–Solomon checks are proved by interpolation, without enumeration
(`LaguerreArcs/ReedSolomon.lean`): two distinct coefficient vectors give a nonzero polynomial `D` of
degree `≤ k - 1`; the words agree at a finite column iff it is a root of `D`, and if they also agree
at infinity, `deg D ≤ k - 2`; so they agree in fewer than `k` columns, and `isOA_of_card_of_agree`
(`Mds.lean`) applies. The axiomatic examples come from the converse translation
(`LaguerreArcs/FromOA.lean`): the graphs `{(j, w j)}` of the words of an orthogonal array of
strength 3 and index 1 on `q + 1` columns, `q ≥ 2`, are the circles of a Laguerre plane of order
`q` with parallelism "same column" ((L2) is `card_touch_at_through` of `Tangent.lean`), and the
graph of an arc in the sense of `IsArc` is a `(q + 1)`-arc. This shows that the axiomatic
definition is not vacuous; it is not part of the claim set.

## Structure of the proof

Notation: `agr u v` the set of columns where `u` and `v` agree; circles `u ≠ v` with
`|agr u v| = 1` touch (Berührung). `P = (g, K g)` is the point of the arc on generator `g`,
`Z` the `q²` circles through `P`, `𝓔` the `q³ − q²` other circles, `T` the `q` circles of `Z` with
exactly one further point of `K` (tangents), `k(E)` the number of common points of `E ∈ 𝓔` and `K`,
`t(E)` the number of `C ∈ T` touching `E`.

| Package | File | Content | Source (section of the read-through) | Lines |
|---|---|---|---|---|
| 1 | `Defs`, `Sanity`, `Corollary` | statement, sanity check `q = 3`, reductions of the corollaries | §4 (K3) | 270 |
| 2 | `Basic` | index-1 counts (`1`, `q`, `q²` circles through 3, 2, 1 points), two circles share `≤ 2` points, fan lemma | 1.1 | 180 |
| 2 | `Tangent` | F1 core: one circle through a point touching a circle at a given point; `q − 1` circles touch a circle at a point; `q` touching circles through a point | 1.1 | 170 |
| 2 | `Rules` | mixed sum, parity `(*)`, rule (3), rule (4), F3 | 1.3 | 360 |
| 3 | `Oval` | touching pencils (F1); ovals at a point; `q` tangents; F2: exactly one tangent in every pencil (K1); two tangents do not touch at `P` (K2) | 1.1, 1.2, 2.3 | 240 |
| 3 | `Local` | a circle off a point is an oval there; V(a) and V(d) (upper bounds), V(b) (lower bound), triple bound from F3 | 2.1, 2.2 | 170 |
| 3 | `ArcT` | T(a): an arc is an oval at each of its points; Lemma P | 2.3, 2.4 | 130 |
| 4 | `Moments` | binomial moment identity; steps 1, 2, 4 | §3 | 240 |
| 4 | `Arith` | steps 3 and 5 for an abstract finite family; `4 C(q,3) ≤ C(q,2)(q − 1)` ⇒ `q ≤ 5` | §3 | 120 |
| 4 | `SatzK`, `Solution` | assembly | | 110 |
| 5 | `Defs` | axiomatic Laguerre planes (L1)–(L4), order, `k`-arcs | | 50 |
| 5 | `Axiomatic` | translation axiomatic plane with arc ⇒ orthogonal array with arc; `no_arc_laguerrePlane` | | 180 |
| 5 | `Mds` | code with `q ^ t` words and fewer than `t` agreements ⇒ `IsOA t`; `no_mds_code` | | 80 |
| 5 | `ReedSolomon` | doubly extended Reed–Solomon codes over `ZMod 7`, by interpolation (check `q = 7`) | | 200 |
| 5 | `FromOA`, `SanityAxiomatic` | converse translation orthogonal array ⇒ axiomatic plane; examples `q = 3`, `q = 7` | | 240 |

**Deviation from the paper proof (shorter, same counts).** Steps 3 and 5 only need inequalities
between the moments: `Σ t ≤ Σ k`, `Σ C(k,2) ≤ Σ C(t,2)`, `Σ C(t,3) ≤ Σ C(k,3)` and `Σ t k ≤ Σ k`.
With `f(n) = [n odd] − n + 2 C(n,2) − 4 C(n,3)` (so `f(n) ≤ 0`, with equality exactly for `n ≤ 3`),
the parity coupling (Lemma P) gives equal sums of the parity indicators, and the three moment
inequalities give `0 = Σ_E f(k(E)) ≤ Σ_E f(t(E))`, while `f(t(E)) ≤ 0` pointwise. Hence equality
holds: `t(E) ≤ 3` for every `E` and the three moment inequalities are equalities (`arith_core`). The
bound on the mixed moment `Σ t k` is used in the final estimate, with the pointwise bound
`(t − k)² ≤ 4 ([k ≥ 2] + [t ≥ 2])`. So V(a) and V(d) are used as upper bounds, V(b) as a lower
bound, and instead of V(c) (exactly one common toucher of three tangents) only "at most one" is
needed, which is F3 directly: two such circles would have three common touching circles through
`P`. Hence Qvist's theorem for affine points (zero or two tangents) and the second half of T(b)
are not used; only its special case for directions (K1, K2) is needed, proved directly by parity.
The final inequality of `Arith` (`4 C(q,3) ≤ C(q,2)(q − 1)`, i.e. `q ≤ 5`) is obtained from the
mixed-moment bound and differs from step 5 of the source.

No `sorry` outside `Challenge.lean` (the statements), no `native_decide`.

## Literature and priority

* **Bush (1952)**: index-one arrays of strength `t` over `q` symbols, `q` odd, `3 ≤ t ≤ q`, have at
  most `q + t − 2` columns; for `q ≤ t` at most `t + 1`. `oa_length_le` is one better for odd
  `q ≥ 7` and `4 ≤ t < q`.
* **Known cases.** Miquelian Laguerre planes of odd order `q ≥ 5` have no `(q + 1)`-arc (Bisi and
  Rinaldi 2000, Prop. 2, via conics and Segre's theorem). Laguerre planes of order 5, 7 and 9 are
  classified and Miquelian (Steinke 1992 for order 9; see the survey in Monzillo, Penttila and
  Siciliano, Des. Codes Cryptogr. 92 (2024), §1.3), so `q = 5, 7, 9` were known. For codes:
  `q = 5` (Maneri and Silverman 1966; Kounias and Petros 1975) and `q ∈ {5, 7}` (Kokkala, Krotov and Östergård 2015, computer
  classification). For odd prime powers `q ≥ 5`, the projective arc bound in PG(3, q) excludes
  linear `(q + 2, q⁴, q − 1)_q` codes (Segre 1955). Kounias and Petros (1975, Cor. 1) obtained
  `n ≤ q + t − 3` for even `q` not divisible by 36 and `4 ≤ t ≤ q`, a different range.
* **This project**: the proof assumes neither linearity nor the Miquelian property and uses no
  classification. Our documented, non-exhaustive search found no earlier proof of the unrestricted
  odd-order statement. We make no priority claim.
* **Older terminology.** In the language of Heise and Karzel (1972) an index-one orthogonal array
  of strength 4 with `q + 2` columns is a Laguerre 2-structure of order `q`; `no_oa_four` excludes
  them for odd `q ≥ 7`. Heise (1978) excluded strength 3 with `q + 2` columns (and strength 4 with
  `q + 3`) for odd `q`, field-free; `q = 5` at strength 4 was excluded by Maneri and Silverman
  (1966). Sonnino (1995) treats Laguerre planes on a quadratic cone (the classical case).
* **Searches** (documented, non-exhaustive, by AI systems; in `Justus42/covering-arrays-theory`):
  `docs/fernziel/SATZ_K_PRIORITAET_DOT.md` (original texts of Bush, Kounias–Petros, Bisi–Rinaldi,
  Steinke, Alderson–Bruen–Silverman, Kokkala–Krotov–Östergård and Ball checked; a corollary in the
  author's version of Alderson 2005 that seems to state `n ≤ q + k − 3` without assuming `q` even
  is, by its proof and by Alderson–Bruen–Silverman 2007, a statement for even `q` only),
  `docs/fernziel/SATZ_K_PRIORITAET_NACHSUCHE_DOT.md` (older terminology; original texts of Heise
  1978, Heise–Karzel 1972, Heise–Seybold 1975, Silverman 1960, Maneri–Silverman 1966/1971,
  Bruen–Silverman 1983 and Sonnino 1995 checked) and `docs/fernziel/GDR_LITERATURWACHE_SATZ_K.pdf`.
  Not read in full: Heise 1979 (ISNM 46), Heise 1978/79 (Modena), Halder–Heise 1975 and Willems
  1983 / Willems–Thas 1983.

## Building

`lake exe cache get && lake build` in this folder. CI: `.github/workflows/lean.yml`, project entry in
`.github/lean-shards.json` without shards (the whole project is built by the closing job).
