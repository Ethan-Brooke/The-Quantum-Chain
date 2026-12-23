/-
name: APFVoid_ARecorderOfTheSumOrTheDifferenceWithTwoPlacesForTheOriginalAnswer
title: A recorder of the sum or the difference, with two places for the original answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 axis, eventGate, recorder, recorded, writeRecord: the changed last wire and its word. component, fineWord, shown: a part of the number, the word to a leaf, and what each leaf shows.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_original_writer_and_its_entire_task_admit_every_one_of_the_four_choices
import Definitions.Def_APFSeeker_S318_TheEndingsAfterTheCopyAndTheirRawJoints
import Theorems.Thm_APFSeeker_three_paid_endings_share_one_raw_joint_after_the_copy_and_still_have_different_paid_futures

set_option autoImplicit false

namespace Astra.ReceiverRepair318

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local Lead run runAt wireAt last experiment applyWire)

open Seeker.Loss318 Seeker.Close318

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open APFSib.JointSheets

open Astra.RecordRefinement316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

/-- The selected positive coordinate is imaginary for product, real for conjugate. -/
def axis (d : Bool) : Fin 2 := if d then 1 else 0

def eventGate (d : Bool) := gate (only d) d (axis d) false

/-- Replace only the last wire in the two-port experiment. Both pointer cells
    depend on the same retained coordinate. No ending label is an argument. -/
def recorder (d : Bool) : Lead :=
  ((chooseWire (only d)).1, fun j =>
    if j = 17 then eventGate d
    else if j = 12 then .cross (eventGate d)
    else (chooseWire (only d)).2 j)

def recorded (d : Bool) (s : Room) := runAt (recorder d) (last s)

def writeRecord (d : Bool) (w : Local) := (run w false true).append (wireAt (recorder d))

def component (z : GaussianInt) (i : Fin 2) := if i = 0 then z.re else z.im

def fineWord (w : Local) (s : Room) (i : Ending) :=
  Astra.RecordRefinement316.history (afterB w s) s i

def shown (d : Bool) : Ending → GaussianInt
  | .kept => if d then ⟨0,2⟩ else ⟨2,0⟩
  | .oneKnock => if d then ⟨-2,0⟩ else ⟨0,2⟩
  | .threeKnocks => if d then ⟨2,0⟩ else ⟨0,-2⟩

end Astra.ReceiverRepair318
