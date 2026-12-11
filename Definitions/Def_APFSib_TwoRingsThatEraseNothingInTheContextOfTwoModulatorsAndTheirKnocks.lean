/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_TwoRingsThatEraseNothingInTheContextOfTwoModulatorsAndTheirKnocks
title: In the world of record's context of two modulators, a ring that erases nothing for each place, line for line the one of the modulator's context at that place's own cells, and each place's knock: its feed-back, then one step of its ring
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:38 Pacific: "That's better keep pushing". This seat's part (C)
 file in the modulator's context (Def_APFSib_ARingOfTheModulatorThatErasesNothingAndItsKnockTheFeedBackThenOneStepOfIt).
 The context of two modulators and its rings and knocks (Def_APFMark_TwoModulatorsInOneContext), and firstOf and
 secondOf there.
status: SUPPLIED definitions, and a TYPING CHOICE of this seat, as in the modulator's context: the first ring on
 cells 1 to 8 off the list with the cell inside the first mark as its input, the second on cells 10 to 17 with the
 cell inside the second mark. Every other cell is redrawn as it is. Nothing is derived from the inputs.
statement: definitions only, and no claim.
contents: firstRevRingWire, secondRevRingWire, revKnockFirst, revKnockSecond.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ARingOfTheModulatorThatErasesNothingAndItsKnockTheFeedBackThenOneStepOfIt
import Definitions.Def_APFMark_TwoModulatorsInOneContext

set_option autoImplicit false
namespace APFSib.ReversibleRing
open LawsOfForm APFMark.Inside

/-- The first place's ring that erases nothing, in the context of two. -/
def firstRevRingWire : Wire (1, 17) :=
  (fun k => .var k.val, fun j => ![
    .var 2,
    .cross (apart (.var 4) (.var 2)),
    .var 3,
    .cross (apart (.var 5) (.var 2)),
    .cross (apart (.var 6) (.var 2)),
    .cross (apart (.var 8) (.var 2)),
    .var 7,
    apart (.var 9) (.var 2),
    apart (.var 10) (.var 2),
    .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18, .var 19] j)

/-- The second place's ring that erases nothing, in the context of two. -/
def secondRevRingWire : Wire (1, 17) :=
  (fun k => .var k.val, fun j => ![
    .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10,
    .var 11,
    .cross (apart (.var 13) (.var 11)),
    .var 12,
    .cross (apart (.var 14) (.var 11)),
    .cross (apart (.var 15) (.var 11)),
    .cross (apart (.var 17) (.var 11)),
    .var 16,
    apart (.var 18) (.var 11),
    apart (.var 19) (.var 11)] j)

/-- The first place's knock with its ring that erases nothing. -/
def revKnockFirst (z : St twoModulators) : St twoModulators :=
  runWire twoModulators.dims firstRevRingWire (runWire twoModulators.dims (feedBack twoModulators 0 0) z)

/-- The second place's knock with its ring that erases nothing. -/
def revKnockSecond (z : St twoModulators) : St twoModulators :=
  runWire twoModulators.dims secondRevRingWire (runWire twoModulators.dims (feedBack twoModulators 1 9) z)

end APFSib.ReversibleRing
