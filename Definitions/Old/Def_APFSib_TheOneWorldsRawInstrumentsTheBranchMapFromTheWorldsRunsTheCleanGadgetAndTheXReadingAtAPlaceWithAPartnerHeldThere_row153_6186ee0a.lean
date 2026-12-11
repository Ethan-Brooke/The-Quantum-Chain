/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere
title: The one world's raw instruments for the join. A situation; a raw instrument (branches, their operators and
 their next situations, with no proof attached); the branch map the world's own run leaves, read on the carrier's two
 parts from the two unit numbers; and the clean gadget and the x-reading at a place with a partner held there, each
 operator the world's branch map scaled by one number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:37 Pacific: "Good proceed". The builder's MSG_236 (12:20): "Your
 proposal for the join: agreed. S := Bool × Fin 3 × V3, and A s listing the gadget, the x-reading and the quarter
 word. Please draw the Def and the gadget's and x-reading's shape checks." This seat's NOTE of 12:19, section 3. The
 bridge's row (row 112), whose reading of a run from the two unit numbers this branch map follows; the joint's ticks
 through links, the pair's mark and the pair of two fields as filed.
status: SUPPLIED definitions. Each operator is the world's own run, read; the scale is a parameter, which the theorem
 file sets to one over the square root of the instrument's total weight. Which partner the reset of call 68 holds,
 under call 69's starts, is a parameter here.
statement: in words.
 1. Sit: a situation, the carrying way, its context and its place.
 2. RawInst S: a number of branches, an operator for each and a next situation for each.
 3. branchMap run q1 q2 s2: the matrix whose two columns are the carrier's two parts left by run from the unit number
    with the axis and from the one against it, the carrier read at q1 and the partner at q2 on side s2.
 4. gadgetRun k l p w u v: from the carrier at p holding v and the partner there holding w, the pair's mark on side u
    and the partner's tick along k through l.
    gadgetRaw k l p w r s: four branches, the mark same or opposite, the partner ahead with the axis or behind
    against it; each operator r times the branch map; each ending at s.
 5. xreadRun k1 l1 k2 l2 p w u v: the pair's mark on side u, then the carrier's tick along k1 through l1 and the
    partner's along k2 through l2.
    xreadRaw k1 l1 k2 l2 p w r next: eight branches, the mark same or opposite, the carrier ahead or behind, the
    partner ahead or behind; each operator r times the branch map; each ending at next of the carrier's new place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering

namespace APFSib.WorldInst

/-- 1. A situation: the carrying way, its context, its place. -/
abbrev Sit : Type := Bool × Fin 3 × V3

/-- 2. A raw instrument: branches, their operators and their next situations. -/
structure RawInst (S : Type) : Type where
  n : ℕ
  K : Fin n → M2
  next : Fin n → S

/-- 3. The branch map a run leaves, read on the carrier's two parts from the two unit numbers. -/
def branchMap (run : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 : V3) (s2 : Bool) : M2 :=
  !![APFBridge.cpart s2 (run APFBridge.e1 q1 q2).1, APFBridge.cpart s2 (run APFBridge.e2 q1 q2).1;
    APFBridge.cpart s2 (run APFBridge.e1 q1 q2).2, APFBridge.cpart s2 (run APFBridge.e2 q1 q2).2]

/-- 4. The clean gadget's run. -/
def gadgetRun (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (u : Bool) (v : Num4) : APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickSecondThrough k l
    (APFPaper6.TwoWaysGrid.madePairF p u (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))

/-- 4. The clean gadget's raw instrument: branch j is the mark on the same side for j < 2, the partner ahead for j
even. -/
def gadgetRaw {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S) : RawInst S where
  n := 4
  K := ![r • branchMap (gadgetRun k l p w true) p (ahead k p) true,
    r • branchMap (gadgetRun k l p w true) p (behind k p) false,
    r • branchMap (gadgetRun k l p w false) p (ahead k p) true,
    r • branchMap (gadgetRun k l p w false) p (behind k p) false]
  next := fun _ => s

/-- 5. The x-reading's run. -/
def xreadRun (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3) (w : Num4) (u : Bool) (v : Num4) :
    APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickSecondThrough k2 l2 (APFSib.Links.tickFirstThrough k1 l1
    (APFPaper6.TwoWaysGrid.madePairF p u (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w))))

/-- 5. The x-reading's raw instrument: the mark on the same side for the first four branches; within each four, the
carrier ahead for the first two, the partner ahead for the first and third. -/
def xreadRaw {S : Type} (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ)
    (nxt : V3 → S) : RawInst S where
  n := 8
  K := ![r • branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (ahead k2 p) true,
    r • branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (behind k2 p) false,
    r • branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (ahead k2 p) true,
    r • branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (behind k2 p) false,
    r • branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (ahead k2 p) true,
    r • branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (behind k2 p) false,
    r • branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (ahead k2 p) true,
    r • branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (behind k2 p) false]
  next := ![nxt (ahead k1 p), nxt (ahead k1 p), nxt (behind k1 p), nxt (behind k1 p),
    nxt (ahead k1 p), nxt (ahead k1 p), nxt (behind k1 p), nxt (behind k1 p)]

end APFSib.WorldInst
