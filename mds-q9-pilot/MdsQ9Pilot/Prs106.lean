/-
Instanz des Pilots: `PRS(10,6)_9` (`m = 4`), Radius höchstens 3, Zertifikat `cert6`
(6561 Nebenklassenvertreter), geprüft mit Kernel-`decide` (`decide +kernel`, kein `native_decide`).
-/
module

public import MdsQ9Pilot.Radius
public import MdsQ9Pilot.Cert6

@[expose] public section

namespace MdsQ9Pilot

/-- Der Checker besteht das Zertifikat (Kernel-Auswertung). -/
theorem cert6_ok : checkAll 4 3 0 cert6 = true := by
  decide +kernel

/-- Endschritt `t = 7` (Nr. 330): `PRS(10,6)_9` hat Überdeckungsradius höchstens 3, also hat kein
Wort mit allen Codewörtern höchstens 6 Übereinstimmungen. -/
theorem prs_10_6_radius_le_three :
    ∀ x : Fin 10 → F9, ∃ c ∈ code 4, hammingDist x c ≤ 3 :=
  covering_of_check 4 3 cert6 cert6_ok

end MdsQ9Pilot
