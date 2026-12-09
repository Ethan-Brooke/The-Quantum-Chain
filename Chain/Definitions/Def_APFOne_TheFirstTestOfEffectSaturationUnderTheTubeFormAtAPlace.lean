/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_TheFirstTestOfEffectSaturationUnderTheTubeFormAtAPlace
title: The first test of effect saturation, under the tube form at a place: the line of a way's two sides with a Gaussian-rational slope, singled out when some list of steps through the tube form's links, then a making, leaves weight nought exactly on it; and the test, that every such line is singled out
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 11:57 Pacific: "Do the housekeeping, then start the far end: the
 target theorem with Paper 5's four saturation conditions as named Ks, and the (1,1)/(1,-1) pair as the first test
 of effect saturation." Sib's MSG_157 and her correction of 12:00, relayed by the author at 12:09: that pair is the
 mirror pair, already told apart under the tube form; her proposed first test: "under the tube form, at a place,
 for one way, is every line of the two sides with Gaussian-rational slope the line that some word followed by a
 making leaves nought?" The tube form (Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace).
status: SUPPLIED. Names for the test only. The test is a question; nothing here says it holds.
statement: in words. OnLine says a way's number lies on the line where a times its part with the axis, plus b times
 its part against, is nought, for Gaussian numbers a and b given by their two whole parts each. SingledOut says some
 list of steps through the tube form's links, then a making of some side, leaves weight nought at the place exactly
 on the line. EveryLineSingledOut says every line with a and b not both nought is singled out at the place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TubeForm.FirstTest

/-- The number lies on the line where `a` times its part with the axis plus `b` times its part against it
is nought; `a = a1 + i a2`, `b = b1 + i b2`. -/
def OnLine (a1 a2 b1 b2 : ℤ) (v : Num4) : Prop :=
  a1 * v.r - a2 * v.x + b1 * v.y - b2 * v.z = 0 ∧ a1 * v.x + a2 * v.r + b1 * v.z + b2 * v.y = 0

/-- The line is singled out at `p`: some list of steps through the tube form's links, then a making of some
side, leaves weight nought at `p` exactly on the line. -/
def SingledOut (p : V3) (a1 a2 b1 b2 : ℤ) : Prop :=
  ∃ (l : List APFOne.Mirror.OneStep) (s : Bool),
    ∀ v : Num4, recordWeightAt tubeFormLinks l s p v = 0 ↔ OnLine a1 a2 b1 b2 v

/-- The first test of effect saturation at `p`: every line with Gaussian-rational slope is singled out. -/
def EveryLineSingledOut (p : V3) : Prop :=
  ∀ a1 a2 b1 b2 : ℤ, ¬ (a1 = 0 ∧ a2 = 0 ∧ b1 = 0 ∧ b2 = 0) → SingledOut p a1 a2 b1 b2

end APFOne.TubeForm.FirstTest
