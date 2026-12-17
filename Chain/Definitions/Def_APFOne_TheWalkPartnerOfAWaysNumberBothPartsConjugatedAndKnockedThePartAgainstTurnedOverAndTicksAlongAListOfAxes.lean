/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 732; research, record 196)
name: APFOne_TheWalkPartnerOfAWaysNumberBothPartsConjugatedAndKnockedThePartAgainstTurnedOverAndTicksAlongAListOfAxes
title: The walk partner of a way's number: both parts conjugated and knocked, the part against turned over; and ticks
 along a list of axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:27 Pacific: "finish it", of RK1's converse.
status: SUPPLIED definitions: cj (both parts conjugated), ph (the knock's power as a Gaussian unit, counted round
 four), kp (the knock done that many times), partner, sOf (a place's sum of coordinates round four), ticksAlong.
statement: cj; ph; kp; partner; sOf; ticksAlong.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.WalkPartner

/-- Both parts of a way's number conjugated. -/
def cj (q : Num4) : Num4 := ⟨q.r, -q.x, q.y, -q.z⟩

/-- The knock's power counted round four, as a Gaussian unit: 1, i, minus 1, minus i. -/
def ph (n : ZMod 4) : ℤ × ℤ :=
  if n.val = 0 then (1, 0) else if n.val = 1 then (0, 1) else if n.val = 2 then (-1, 0) else (0, -1)

/-- The knock done a number of times, counted round four. -/
def kp (n : ZMod 4) (q : Num4) : Num4 := APFPaper6.TwoWays.cmul (ph n).1 (ph n).2 q

/-- The partner of a number under a power of the knock: both parts conjugated and knocked, the part against the
axis turned over. -/
def partner (n : ZMod 4) (q : Num4) : Num4 :=
  ⟨(kp n (cj q)).r, (kp n (cj q)).x, -(kp n (cj q)).y, -(kp n (cj q)).z⟩

/-- A place's sum of coordinates, counted round four. -/
def sOf (p : V3) : ZMod 4 := ((p.x + p.y + p.z : ℤ) : ZMod 4)

/-- The field after ticks along a list of axes. -/
def ticksAlong (ks : List (Fin 3)) (ψ : V3 → Num4) : V3 → Num4 := ks.foldl (fun φ k => tickField k φ) ψ

end APFOne.WalkPartner
