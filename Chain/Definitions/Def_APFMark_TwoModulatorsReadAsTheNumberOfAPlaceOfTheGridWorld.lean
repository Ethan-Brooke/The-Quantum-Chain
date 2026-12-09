/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
title: Two modulators read as the number of a place of the grid world: a value as a whole sign, the two outputs of the first modulator on the first heading and of the second on the second, and one modulator alone as a number wholly on the first heading
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 16:41 Pacific time: "yes", in answer to this seat's question "Shall I
 join the two worlds next, with the modulator's knock as the turn that keeps no record and the grid world's
 makings as the recorded steps?" A direction. No ruling.
 The reading of the outputs as signs is pass 207's (Def_APFMark_TheModulatorsTwoOutputsReadAsSigns), with
 its choice: "Which is which is a choice." The number of a way is the grid world's
 (Def_APFPaper6_TurnRule3).
status: SUPPLIED definitions: a READING of states of the worlds of arrangements as numbers of the grid
 world. It joins the two worlds at the level of what a place holds. It is not one world: no fragment of
 either world is made a fragment of the other here. No declared input is consumed.
statement: signZ; numOfTwo; numOfOne.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheModulatorsTwoOutputsReadAsSigns
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

namespace APFMark.Inside

/-- A value read as a whole sign: unmarked is one, marked is minus one. The same choice as `signOf`. -/
def signZ (b : Bool) : ℤ := if b then -1 else 1

/-- The number of a place of the grid world that two modulators read as: the two outputs of the first
on the first heading, the two outputs of the second on the second. -/
def numOfTwo (z1 z2 : St modulator) : APFPaper6.TurnRule3.Num4 :=
  ⟨signZ ((readsCell z1).2 3), signZ ((readsCell z1).2 7), signZ ((readsCell z2).2 3),
    signZ ((readsCell z2).2 7)⟩

/-- One modulator alone, read as a number wholly on the first heading. -/
def numOfOne (z : St modulator) : APFPaper6.TurnRule3.Num4 :=
  ⟨signZ ((readsCell z).2 3), signZ ((readsCell z).2 7), 0, 0⟩

end APFMark.Inside
