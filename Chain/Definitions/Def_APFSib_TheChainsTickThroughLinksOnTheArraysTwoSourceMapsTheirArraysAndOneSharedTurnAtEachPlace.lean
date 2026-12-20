/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_TheChainsTickThroughLinksOnTheArraysTwoSourceMapsTheirArraysAndOneSharedTurnAtEachPlace
title: For the chain's own ticks through links (APFSib.Links.tickFirstThrough and tickSecondThrough): a two-source
 map applied to the first way's number at each part of the second (colTwo) and to the second way's number at each part
 of the first (rowTwo); what a tick through links does at a place (tickSource); its two arrays (tickA from behind,
 tickB from ahead); and one turn at each place shared by both ways (sharedTurnAtEach)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 18:17: "Tighten the loose stuff", of this seat's packet Closet dfeffcb (Sib 584).
status: SUPPLIED definitions, this seat's, on the chain's APFPaper6.TwoWaysGrid.swapJ, APFSib.Links.trueFrom, iPow,
 turnFirstAtEach, turnSecondAtEach, APFPaper6.MarkWorld.relay and APFPaper6.MarkGrid.behind, and on the companion
 files copied unchanged from Closet 2b9f524 and dfeffcb. tickSource k lnk p is the map tickThrough applies at p: the
 number from behind relayed and turned by the link behind, its first part; the number from ahead relayed and turned
 back by the link at p, its second part. sharedTurnAtEach g turns both ways at each place by the same count.
statement: colTwo, rowTwo, tickSource, tickA, tickB, sharedTurnAtEach.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_P10sSectorAsTheChainsJointTheArraysOfTheChainsMapsAndTicksThroughOneSharedLinkField
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFSib.P10Tightened

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.TheSharedTurnAndTheTwoSectors Matrix

/-- A joint whose first way's number at each part of the second is drawn by h from two joints. -/
def colTwo (h : Num4 → Num4 → Num4) (J1 J2 : Joint2) : Joint2 :=
  APFPaper6.TwoWaysGrid.swapJ
    (h (APFPaper6.TwoWaysGrid.swapJ J1).1 (APFPaper6.TwoWaysGrid.swapJ J2).1,
      h (APFPaper6.TwoWaysGrid.swapJ J1).2 (APFPaper6.TwoWaysGrid.swapJ J2).2)

/-- A joint whose second way's number at each part of the first is drawn by h from two joints. -/
def rowTwo (h : Num4 → Num4 → Num4) (J1 J2 : Joint2) : Joint2 := (h J1.1 J2.1, h J1.2 J2.2)

/-- What the chain's tick through links does at p, from the number behind and the number ahead. -/
def tickSource (k : Fin 3) (lnk : V3 → ZMod 4) (p : V3) (u w : Num4) : Num4 :=
  APFSib.Links.trueFrom (APFSib.Links.iPow (lnk (APFPaper6.MarkGrid.behind k p)) (APFPaper6.MarkWorld.relay u))
    (APFSib.Links.iPow (-(lnk p)) (APFPaper6.MarkWorld.relay w))

/-- Its array on the number from behind. -/
def tickA (k : Fin 3) (lnk : V3 → ZMod 4) (p : V3) : Matrix (Fin 4) (Fin 4) ℤ :=
  partOneM * knockM ^ (lnk (APFPaper6.MarkGrid.behind k p)).val * relayM

/-- Its array on the number from ahead. -/
def tickB (_k : Fin 3) (lnk : V3 → ZMod 4) (p : V3) : Matrix (Fin 4) (Fin 4) ℤ :=
  partTwoM * knockM ^ (-(lnk p)).val * relayM

/-- Both ways turned at each place by the same count: one turn at each place shared by both. -/
def sharedTurnAtEach (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.turnFirstAtEach g (APFSib.Links.turnSecondAtEach g Ψ)

end APFSib.P10Tightened
