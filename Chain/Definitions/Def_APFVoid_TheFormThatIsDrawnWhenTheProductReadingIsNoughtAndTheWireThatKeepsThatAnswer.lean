/-
name: APFVoid_TheFormThatIsDrawnWhenTheProductReadingIsNoughtAndTheWireThatKeepsThatAnswer
title: The form that is drawn when the product reading is nought, and the wire that keeps that answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. compareAt, zeroHeading: two signed entries compared, alike or opposed; and the form for nought.
 2. zeroRecorder, byHeading, headingHistory: the wire, the state it leaves, and the word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatMarksWhetherAnythingIsLeftAndItsWord
import Theorems.Thm_APFVoid_from_either_original_launch_and_every_sign_setting_one_paid_question_after_the_keeper_tells_whether_anything_is_left

set_option autoImplicit false

namespace Astra.Cancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Meet317

open Seeker.Test231 (allOf)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open APFSib.JointSheets

open Astra.SumKeeper316

-- Compare signed entries, including either zero encoding.

def compareAt (opposite : Bool) (i j k l : Fin 2) : Expr :=
  allOf (eqSign (signedTap true 0 i j) (signedTap (!opposite) 0 k l))
        (eqSign (signedTap false 0 i j) (signedTap opposite 0 k l))

def zeroHeading := allOf (compareAt false 0 0 1 1) (compareAt true 0 1 1 0)

def zeroRecorder : Lead := (fun _ => .cross .blank,fun _ => zeroHeading)

def byHeading (o : Bool) (s : Room) := runAt zeroRecorder (result o s)

def headingHistory (w : Local) (o : Bool) :=
  (((made w o).append (wireAt balance)).append (wireAt addWire)).append (wireAt zeroRecorder)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.Cancel316
