# Laufprotokoll mds-q9-pilot

Rechner: Cloud-Container, 4 Threads Intel Xeon @ 2.10 GHz, 15 GiB RAM. Lean v4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib v4.35.0 (Cache). Zeiten: Wanduhr; Speicher: Spitzen-RSS
der Kindprozesse (`getrusage`), einschließlich Mathlib-Import (≈ 0,8 GiB). Datum 21.12.2026.

## Lauf 1 – Pilot (maßgeblich)

Befehl: `rm -rf .lake/build && lake build` (defaultTargets `MdsQ9Pilot`).

| Modul | Zeit (lake) |
|---|---|
| `MdsQ9Pilot.Radius` | 4,4 s |
| `MdsQ9Pilot.Cert6` | 5,8 s |
| `MdsQ9Pilot.Prs106` (`decide +kernel` über 6561 Einträge) | **39 s** |
| `MdsQ9Pilot.Checks` | 4,1 s |
| gesamt | 53,7 s Wanduhr, Spitzen-RSS **6 778 MiB** |

Axiome (aus dem Log):
`covering_of_check`: propext, Classical.choice, Quot.sound; `cert6_ok`: propext;
`prs_10_6_radius_le_three`: propext, Classical.choice, Quot.sound.

Build-Log: `build.txt` SHA-256 `ecfa8911a2211de01caeb3234e154316067e7b0b742d9ebd54d057f78c615afb`,
gzip `versuche/lean-mds-q9-pilot-lauf1-build.txt.gz` SHA-256 `12c8f02c51616a5fe05096ee5491ee660d3e0ad41c40082c459e47ab02693f37`.

SHA-256 der Quellen:
```
01fb40ee49d51c8f79c6561f41a7a1b146fb878ab9dff302c9980aa60768c310  MdsQ9Pilot/Cert6.lean
855a2fe56eff55f7edfa78b77461747c7a9eb61785fdc5255bf183678c4190e8  MdsQ9Pilot/Checks.lean
dbd59f9d13302fd01147e38ce3cc920787a8a49ebdd5c2d524a7d14778e8836c  MdsQ9Pilot/Prs106.lean
4b0872595c106bd0d0e3b766fdcb116619c163f6afe0c81ede2ec828e944429d  MdsQ9Pilot/Radius.lean
3dc7f1cab6b2f0c26099189659b6c4f6d54c157f7ce878c045a3a159ee8830b2  tools/gen_cert.py
8d3486a835ec057800879fd7654305800bb5b97b0d65ff8aaf542153a22261af  tools/gen_scale_t5.py
f5327122493ee4740e776828a5d661c1306682c523702e0c1f3024e8ad74b9e7  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
```

## Lauf 2 – Skalierung t = 5 (nur Messung)

`python3 -I tools/gen_scale_t5.py` (Breitensuche: Gewicht ≤ 4 erreicht 513 441, ≤ 5 alle 531 441 Syndrome,
Radius 5), dann `lake build Scale.Defs` und `lake build Scale.Part<f>` für f = 0..8 nacheinander.
729 Sätze `chunk<k> : inner 729 <Block> <729k> = true := by decide +kernel`, alle bestanden.
Checker ohne Korrektheitsbeweis (gepackte Tabellen, nur `Nat`-Primitive) – Messwert, kein Satz.

| | Lauf 2a (Dateien unter `Scratch/big/`, gleicher Inhalt bis auf den Importpfad) | Lauf 2b (`Scale/`, Protokoll `versuche/scale-t5-lauf2.txt`) |
|---|---|---|
| Wanduhr Summe 9 Dateien | 514 s | 438 s (lake: 386 s) |
| Spitzen-RSS je Datei | 3 156 MiB | 3 154 MiB |

SHA-256 der erzeugten Dateien (Lauf 2b):
```
f4c656fea2692d14bbfc8d2c09c623af2802d59a6d02bac0d499a14e6ff6403f  Scale/Defs.lean
c474bc87aaf1959023a614d85c983e0684c358054e1ee6330a7eaf6e6ce7d1b2  Scale/Part0.lean
2fd8bfc5823be6a2f4ce909d9e1334ba4562fe64b6b4c8002d205dcebdd0e69d  Scale/Part1.lean
dec718653b2d24e59c940dfa20bd4344ada0c826e3988e4345c42f246b6b40e9  Scale/Part2.lean
bd9feab4df3ec8db38b0884b2c2cb21567a890109ff79bd1960af6d083d408f3  Scale/Part3.lean
c9f45f6040e75d5e60bf905a2c79bbbbfd2333f14ecf4f0c4a13b6fa3afbe0be  Scale/Part4.lean
5094a62ba40c76232559539e4ed974d802e6649c42cd8cf9c268475cb0d1882c  Scale/Part5.lean
58482b0bf7dc2aca5c0f97d88faa114df8056f4e785638915427a9a8e47095fb  Scale/Part6.lean
bfeb90984018a553efcaa8014d0cba5eb89f45fb7089c82d50eaf9d1b9c9d4ed  Scale/Part7.lean
e67efdb05e55dd58c5708f44f3b4c73cc86f5f938dcb4c83cb3b067975b6b9f8  Scale/Part8.lean
```

## Mikromessungen (nicht eingecheckt, Werte im Bauplan §4.2)

- Präfixe des generischen Checkers in je einer Deklaration: 729 / 2187 / 6561 Einträge → 3,9 / 17,2 / 62 s.
- Schneller Checker, 6561 Einträge in einer Deklaration: 2,6 s, 5,2 GiB.
- Schneller Checker, 59 049 Einträge in **einer** Deklaration: Speichermangel (> 12 GiB), abgebrochen.
- `land/xor/lor` auf 20 000-Bit-Zahlen: 64 Schritte à 4 Operationen 4,8 ms; `Nat.log2` auf 8 solchen Zahlen 15 s
  (im Kernel nicht beschleunigt).
