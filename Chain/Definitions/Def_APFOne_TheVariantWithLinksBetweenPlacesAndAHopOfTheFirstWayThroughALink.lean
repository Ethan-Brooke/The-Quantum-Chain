/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheVariantWithLinksBetweenPlacesAndAHopOfTheFirstWayThroughALink
title: Call 32 and call 25: the variant with a link for the first way between each place and its neighbour along each axis, a hop of the first way through that link, the turns that act on those links, and the tie read in the other order
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 06:08 Pacific: "Proceed as advised on the tee ups-" (call 25 among them) and
 "Let's build the one world and close the open items", with call 32 taken as advised at 05:59.
 Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink (SL, turnL).
 Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily (gainSecond). Def_APFOne_WhatCanBeFoundInTurnFromAJoint.
status: SUPPLIED definitions. The hop moves the first way one place along an axis, carrying it through the
 link it crosses; it is not the grid's own tick, which runs the turn rule. A link between places is kept
 for each way; this file types the first way's. Not yet a world of the declared forms.
statement: in words.
 1. stepUp k p and stepDown k p: the neighbour of p one place up or down along axis k.
 2. SL2: the variant's state with a link for the first way from each place to its neighbour up each axis.
 3. turn1 p: the first way turned at p, with the variant's links at p and the first way's links into and
    out of p turned too.
 4. turn2 p: the second way turned at p; the first way's links between places untouched.
 5. hop1 k: the first way moved one place up axis k, turned over on the way where the link it crosses is odd.
 6. foundInTurnRev J: the combinations of sides on which the second way can be found and then the first.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink
import Definitions.Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily
import Definitions.Def_APFOne_WhatCanBeFoundInTurnFromAJoint

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

/-- 1. The neighbour one place up axis `k`. -/
def stepUp (k : Fin 3) (p : V3) : V3 :=
  ⟨p.x + (if k = 0 then 1 else 0), p.y + (if k = 1 then 1 else 0), p.z + (if k = 2 then 1 else 0)⟩

/-- The neighbour one place down axis `k`. -/
def stepDown (k : Fin 3) (p : V3) : V3 :=
  ⟨p.x - (if k = 0 then 1 else 0), p.y - (if k = 1 then 1 else 0), p.z - (if k = 2 then 1 else 0)⟩

/-- 2. The variant's state with the first way's links between places. -/
abbrev SL2 : Type := SL × (Fin 3 → V3 → Bool)

/-- 3. The first way turned at `p`, with every link at `p` and its links into and out of `p`. -/
def turn1 (p : V3) (x : SL2) : SL2 :=
  (turnL true p x.1, fun k q => if q = p ∨ q = stepDown k p then !x.2 k q else x.2 k q)

/-- 4. The second way turned at `p`. -/
def turn2 (p : V3) (x : SL2) : SL2 := (turnL false p x.1, x.2)

/-- 5. The first way moved one place up axis `k`, through the link it crosses. -/
def hop1 (k : Fin 3) (x : SL2) : SL2 :=
  (((x.1.1.1, fun a q =>
      if x.2 k (stepDown k a) then APFOne.TheRing.turnFirst (x.1.1.2 (stepDown k a) q)
      else x.1.1.2 (stepDown k a) q), x.1.2), x.2)

/-- 6. The second way found first, then the first. -/
def foundInTurnRev (J : APFPaper6.TwoWays.Joint2) : Unit → APFOne.ByTheTie.Two → Prop := fun _ x =>
  APFPaper6.TwoWays.secondOpen (x 1) J ∧ APFPaper6.TwoWays.firstOpen (x 0) (APFOne.TheSquare.gainSecond (x 1) J)

end APFOne.Linked
