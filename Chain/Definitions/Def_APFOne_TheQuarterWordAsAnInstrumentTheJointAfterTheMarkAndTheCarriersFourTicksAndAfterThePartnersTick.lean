/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 296, 2026-11-29; not gated, not reviewed)
name: APFOne_TheQuarterWordAsAnInstrumentTheJointAfterTheMarkAndTheCarriersFourTicksAndAfterThePartnersTick
title: The quarter word as an instrument: the joint after the pair's mark at a place, the carrier (the first way) and the partner (the second way) holding their numbers there, and the carrier's four ticks from a context under the tube form; and the same, then the partner's one tick along the axis after next
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:07 Pacific: "Proceed". The split of Sib's MSG_227, agreed in this
 seat's MSG_229: the quarter word's operators at the twelve classes are this seat's. This seat's NOTE of 11:48 (the
 quarter word, exact, at the twelve classes with Sib's coins). Sib's call-67 file (row 144), whose joint this
 follows; the one world's runFirst, tickSecondThrough, tubeFormLinks, madePairF, pairF and onlyAt; axesFrom (pass
 290).
status: SUPPLIED definitions, two names for runs of the one world's own steps. Nothing is derived from the inputs.
statement: in words.
 1. qwFour c P u v w: the joint field after the pair's mark at P on side u (the same side if true, opposite sides if
    false), on the joint of the carrier holding v at P alone and the partner holding w at P alone, followed by the
    carrier's four ticks along axesFrom c 4, each through the tube form's links.
 2. qwMeet c P u v w: qwFour c P u v w followed by the partner's one tick along axis c + 2 through the tube form's
    links: the axis after next, which is the partner's next axis when its coin was left by four ticks from context c.
note: The partner's number w is the coin of the reset under calls 68 and 69. Reading the carrier's place after
 qwFour, and the partner's place after qwMeet where the two fields meet, gives the quarter word's branches. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.QuarterWord

/-- 1. The joint after the pair's mark at `P` and the carrier's four ticks from context `c`. -/
def qwFour (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) : APFPaper6.TwoWaysGrid.JField :=
  APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
    (APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.pairF (onlyAt P v) (onlyAt P w)))

/-- 2. The same, then the partner's one tick along axis `c + 2`. -/
def qwMeet (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) : APFPaper6.TwoWaysGrid.JField :=
  tickSecondThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (qwFour c P u v w)

end APFOne.QuarterWord
