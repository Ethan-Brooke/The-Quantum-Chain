/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
title: The tube form, links of a way that give a loop count of one on every square of the plane of the first two axes whose corners have both coordinates even; a place moved by another; a field moved; links read from a moved place; a word moved; the weight a word through links leaves at any place; and the class of a place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 13:31 Pacific: "yes, proceed as advised" (Amendment C to THE ONE PLAN, step 2); 14:12:
 "Sorry - tube form. And it will come in handy later for the kernal. Proceed."; 14:25: "Correct this error - it
 is tube form not tube farm". This file restates the file of pass 248 under the name the author gives; no
 statement or proof is changed. This seat's scripts outside Lean (13:16 to 14:13 Pacific).
 Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint.
status: SUPPLIED definition. Nothing is derived from the inputs. The tube form is the world of record's links by
 the author's word of 13:31, standing on script until typed.
statement: in words.
 1. vadd p a and vsub p a: a place moved by a, forward and back.
 2. tubeFormLinks: on a step along the second axis from a place whose second coordinate is even, the count of places
    with even first coordinate from nought up to it, read in quarter turns; nought on every other step.
 3. moveField a ψ: the field ψ moved by a.
 4. pullLinks a L: the links L read from places moved by a.
 5. moveStep a and moveWord a l: a step, and a list of steps, with every making moved by a.
 6. recordWeightAt L l s p v: the weight a list through L leaves at p, read by the making there on side s, from v
    held at p alone.
 7. classOf p: the place whose first two coordinates are those of p taken modulo two, and whose third is nought.
 8. partwayAt p: one tick, the making with the axis one along the second axis from p, and five ticks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.TubeForm

/-- 1. A place moved by `a`. -/
def vadd (p a : V3) : V3 := ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩

/-- 1. A place moved back by `a`. -/
def vsub (p a : V3) : V3 := ⟨p.x - a.x, p.y - a.y, p.z - a.z⟩

/-- 2. The tube form. -/
def tubeFormLinks : APFOne.Quarter.LinksQ := fun k p =>
  if k = 1 ∧ p.y % 2 = 0 then (((p.x + 1) / 2 : ℤ) : ZMod 4) else 0

/-- 3. A field moved by `a`. -/
def moveField (a : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ (vsub p a)

/-- 4. Links read from places moved by `a`. -/
def pullLinks (a : V3) (L : APFOne.Quarter.LinksQ) : APFOne.Quarter.LinksQ := fun k q => L k (vadd q a)

/-- 5. A step with its making moved by `a`. -/
def moveStep (a : V3) : APFOne.Mirror.OneStep → APFOne.Mirror.OneStep
  | .tick k => .tick k
  | .make q s => .make (vadd q a) s
  | .knock => .knock

/-- 5. A list of steps with every making moved by `a`. -/
def moveWord (a : V3) (l : List APFOne.Mirror.OneStep) : List APFOne.Mirror.OneStep := l.map (moveStep a)

/-- 6. The weight a list through the links leaves at `p`. -/
def recordWeightAt (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (APFOne.Mirror.runThrough L l (onlyAt p v) p))

/-- 7. The class of a place. -/
def classOf (p : V3) : V3 := ⟨p.x % 2, p.y % 2, 0⟩

/-- 8. The word with a making partway, from `p`. -/
def partwayAt (p : V3) : List APFOne.Mirror.OneStep :=
  [.tick 1, .make (vadd p ⟨0, 1, 0⟩) true, .tick 2, .tick 0, .tick 1, .tick 2, .tick 0]

end APFOne.TubeForm
