/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_OnceRoundInTheMarkWorldTheStateAfterFourRoundsOfTheThreeAxesAPartOfTheNumberAndTheSignOfAPart
title: Once round in the mark world: the state after four rounds of the three axes, a part of the number, and the
 sign of a part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 11:29 Pacific: "yes, The occupant of record keeps a record of both its
 marks but the occupant in raw form is in superposition - a mobious strip. is this part of what we will try in
 lean next?" His words are NOT recorded here as a ruling. The builder's theorem of the mark world that four
 rounds of the three axes are the reverse, sixty-four times (four_rounds_of_the_three_axes_are_the_reverse),
 which these definitions follow.
status: SUPPLIED definitions, and typing choices of this seat. That twelve turns do what `onceRound` says is the
 builder's theorem, called in the theorem file that uses these. That the step of re-entry of the mark world is
 `onceRound` is a CHOICE and is not ruled. The sign of a part is a reading of the raw state; it is not one of the
 context's distinctions as the source data types them.
statement: in words.
 1. (onceRound) The state after four rounds of the three axes: the six records as they were, and each part of
    the number its own reverse, sixty-four times.
 2. (partOf) One of the four parts of a number, by its place.
 3. (signOf) The sign of a part of what a state holds: whether that part is above nought.
note: Nothing here says the author's Möbius strip is this and no other thing. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_LongWaves3
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.OnceRound

open APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- The state after four rounds of the three axes: the records as they were, each part reversed, sixty-four
times. -/
def onceRound (x : St) : St := (x.1, nscale (-64) x.2)

/-- One of the four parts of a number. -/
def partOf (j : Fin 4) (q : Num4) : ℤ := ![q.r, q.x, q.y, q.z] j

/-- The sign of a part of what a state holds: whether the part is above nought. -/
def signOf (j : Fin 4) (x : St) : Bool := decide (0 < partOf j x.2)

end APFSib.OnceRound
