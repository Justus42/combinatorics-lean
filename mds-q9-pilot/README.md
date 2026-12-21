# mds-q9-pilot – Messpilot zum Lean-Bauplan MDS q = 9

Auftrag: `Justus42/covering-arrays-theory`, `docs/fernziel/LEAN_MDS_Q9_BAUPLAN_OPUS.md` (Stufe 0, §4).
Kein Registereintrag, keine `comparator.json`; nicht in der CI-Matrix. Wird in Stufe 2 in ein Projekt
`mds-q9/` überführt und dann gelöscht.

## Inhalt

| Datei | Inhalt |
|---|---|
| `MdsQ9Pilot/Radius.lean` | `GF(9) = Z₃[i]`, Prüfmatrix (Normkurve), Syndrom, Code; generischer Checker `checkAll` und Korrektheitssatz `covering_of_check` (jedes Wort hat Abstand ≤ `w` vom Code, wenn der Checker das Zertifikat annimmt) |
| `MdsQ9Pilot/Cert6.lean` | Zertifikat: 6561 Nebenklassenvertreter von `PRS(10,6)_9` (erzeugt von `tools/gen_cert.py 4 3 cert6`) |
| `MdsQ9Pilot/Prs106.lean` | `cert6_ok` (`decide +kernel`) und `prs_10_6_radius_le_three` |
| `MdsQ9Pilot/Checks.lean` | `#print axioms` |
| `tools/gen_cert.py` | Erzeuger der Nebenklassen-Zertifikate |
| `tools/gen_scale_t5.py` | Skalierungstest `t = 5` (`PRS(10,4)_9`, 531 441 Nebenklassen) nach `Scale/` – nur Messung, schneller Checker **ohne** Korrektheitsbeweis, nicht eingecheckt, nicht in `defaultTargets` |
| `LAUFPROTOKOLL.md` | Läufe, Zeiten, Speicher, SHA-256 |
| `versuche/lean-mds-q9-pilot-lauf1-build.txt.gz` | volles Build-Log (RULES §7 des Auftragsrepos) |

## Hauptsatz

```lean
theorem MdsQ9Pilot.prs_10_6_radius_le_three :
    ∀ x : Fin 10 → F9, ∃ c ∈ code 4, hammingDist x c ≤ 3
```

`code 4` ist der Kern der Prüfmatrix mit den Spalten `(1, t, t², t³)`, `t ∈ GF(9)`, und `(0, 0, 0, 1)`,
also `PRS(10,6)_9 = [10,6,5]_9`. Endschritt der Kette `t = 7` (Nr. 330): kein Wort hat mit allen Codewörtern
höchstens 6 Übereinstimmungen. Axiome: `propext`, `Classical.choice`, `Quot.sound`; kein `native_decide`.

## Bauen

```
lake exe cache get && lake build                      # Pilot (≈ 1 min, Spitzen-RSS ≈ 6,8 GiB)
python3 -I tools/gen_scale_t5.py                      # optional: Skalierungstest erzeugen
lake build Scale.Defs && for f in 0 1 2 3 4 5 6 7 8; do lake build Scale.Part$f; done   # ≈ 8 min, ≈ 3,2 GiB je Datei
```
