/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_ARingOfTheModulatorThatErasesNothingAndItsKnockTheFeedBackThenOneStepOfIt
title: A ring of the modulator's context that erases nothing, and its knock: the feed-back of the place, then one step of that ring; with the ring read on values, and its undoing on values
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:11 Pacific, "Yes", to the builder's check of the ruling of
 2026-11-18 14:37 HST, relayed in the builder's MSG_145; part (C) there: "a ring that erases nothing … the check
 is whether the knock still turns its place's side, and whether your two bridges (row 92) and the quarter turn
 read off the modulator survive a ring that does not settle". The modulator's context, its feed-back, its ring
 (ringWireIn, read as the archive's eightStep) and its knock (knockIn), all of pass 204.
status: SUPPLIED definitions, and a TYPING CHOICE of this seat. The ring here is not the archive's eightStep.
 It is found to agree with the knock of pass 204 on the four states where the archive's ring is settled, and to be
 one to one on values. It is a bit-permutation of the ring cells, two pairs swapped, with each cell then turned
 over by a fixed pattern and by the cell inside the mark. Nothing is derived from the inputs.
statement: definitions only, and no claim.
contents: apart, revRingWire, revKnock, revRingB, revRingInvB.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
namespace APFSib.ReversibleRing
open LawsOfForm APFMark.Inside

/-- Two expressions told apart: marked exactly when one of them is marked and the other is not. -/
def apart (e f : Expr) : Expr :=
  .cross (.beside (.cross (.beside e f)) (.cross (.beside (.cross e) (.cross f))))

/-- A ring of the modulator's context that erases nothing. The place's own cell and the cell inside its mark
are redrawn as they are. The eight ring cells are redrawn from one another and from the cell inside the mark. -/
def revRingWire : Wire (0, 8) :=
  (fun _ => .var 0, fun j => Fin.cases (motive := fun _ => Expr) (.var 1) (fun k => ![
    .cross (apart (.var 3) (.var 1)),
    .var 2,
    .cross (apart (.var 4) (.var 1)),
    .cross (apart (.var 5) (.var 1)),
    .cross (apart (.var 7) (.var 1)),
    .var 6,
    apart (.var 8) (.var 1),
    apart (.var 9) (.var 1)] k) j)

/-- Its knock: the feed-back of the place, then one step of the ring that erases nothing. -/
def revKnock (z : St modulator) : St modulator :=
  runWire modulator.dims revRingWire (runWire modulator.dims (feedBack modulator 0 0) z)

/-- The ring that erases nothing, read on values: the input, and the eight ring values. -/
def revRingB (a : Bool) (r : Fin 8 → Bool) : Fin 8 → Bool :=
  ![!(xor (r 1) a), r 0, !(xor (r 2) a), !(xor (r 3) a), !(xor (r 5) a), r 4, xor (r 6) a, xor (r 7) a]

/-- Its undoing on values. -/
def revRingInvB (a : Bool) (s : Fin 8 → Bool) : Fin 8 → Bool :=
  ![s 1, xor (!(s 0)) a, xor (!(s 2)) a, xor (!(s 3)) a, s 5, xor (!(s 4)) a, xor (s 6) a, xor (s 7) a]

end APFSib.ReversibleRing
