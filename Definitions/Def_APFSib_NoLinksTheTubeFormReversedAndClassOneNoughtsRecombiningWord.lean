/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_NoLinksTheTubeFormReversedAndClassOneNoughtsRecombiningWord
title: Two more patterns of links to set beside the tube form, no links at all and the tube form reversed, and the recombining word of the class (1, 0) by name
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 15:35 Pacific: "Recombination sounds like gauge. We have a ton of holonomy work also if
 that's of use. Proceed."; 15:54: "Proceed". This seat's file of 15:48 (clause 13's recombining half) and its
 script of 16:05 (the fringe by the loop counts its paths enclose). The builder's pass 249 (tubeFormLinks).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. noLinks: every link nought.
 2. reversedTubeLinks: every link of the tube form taken with the opposite sign.
 3. recombiningWord: from the place (1, 0, 0), nine ticks, the making with the axis at (0, -1, -1), three ticks,
    and the making with the axis at (1, 0, 0); the class (1, 0) word of this seat's file of 15:48.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordForEachClassOfPlaceUnderTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.Mirror APFSib.Holonomy APFOne.TubeForm

namespace APFSib.Flux

/-- 1. No links. -/
def noLinks : APFOne.Quarter.LinksQ := fun _ _ => 0

/-- 2. The tube form reversed. -/
def reversedTubeLinks : APFOne.Quarter.LinksQ := fun k p => -(tubeFormLinks k p)

/-- 3. The recombining word of the class (1, 0). -/
def recombiningWord : List OneStep :=
  nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ threeTicks ++ [.make ⟨1, 0, 0⟩ true]

end APFSib.Flux
