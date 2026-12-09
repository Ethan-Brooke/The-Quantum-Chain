/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheModulatorsTwoOutputsReadAsSigns
title: The two outputs of the modulator's ring read as signs, as one component of the carrier's four coordinates; and two modulators, each in its own context, read as two held components
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's standing word of 2026-11-26, 12:12 Pacific time ("Yes - note there for you now"), under
 which the two seats work through the mailbox on THE ONE PLAN; target T3 of that plan. The other seat's
 message 007 of 13:25 (information, not an instruction) names the carrier of 2026-11-13 as where the
 quarter turn of pass 204 should land.
status: SUPPLIED readings. That a value is read as a sign, and which value reads as one, are choices. One
 modulator fills one component and the other is set to nought. Two modulators are a PAIR OF STATES OF TWO
 CONTEXTS; they are not one context of the world of marks. No declared input is consumed.
statement: signOf; outputsAsCoords; twoAsHeld.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
import Definitions.Def_APFPaper5_K3_CarrierFrame
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFMark.Inside

/-- A value read as a sign: unmarked is one, marked is minus one. Which is which is a choice. -/
def signOf (b : Bool) : ℝ := if b then -1 else 1

/-- The two outputs of the modulator's ring, read as signs, as four coordinates of the carrier: the
first component holds the two signs and the second is nought. -/
def outputsAsCoords (z : St modulator) : ℝ × ℝ × ℝ × ℝ :=
  (signOf ((readsCell z).2 3), signOf ((readsCell z).2 7), 0, 0)

/-- Two modulators, each in its own context, read as two held components. A pair of states of two
contexts; not one context of the world. -/
def twoAsHeld (z1 z2 : St modulator) : APFPaper5.K3.Held2 :=
  ⟨signOf ((readsCell z1).2 3), signOf ((readsCell z1).2 7),
    signOf ((readsCell z2).2 3), signOf ((readsCell z2).2 7)⟩

end APFMark.Inside
