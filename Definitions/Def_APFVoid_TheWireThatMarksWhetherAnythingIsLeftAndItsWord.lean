/-
name: APFVoid_TheWireThatMarksWhetherAnythingIsLeftAndItsWord
title: The wire that marks whether anything is left, and its word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 checkZero, outputRoom, outputWord: the wire, the state it leaves, and the whole word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft
import Theorems.Thm_APFVoid_against_the_same_opposing_reference_the_repeated_sum_leaves_nothing_and_the_mixed_sum_leaves_a_rest_of_squared_size_eight

set_option autoImplicit false

namespace Astra.Cancel316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Source241 (initial)

open Astra.Launch316

-- Preserve the residual entries and store positive answers to both questions.

def checkZero : Lead :=
  (fun _ => .cross .blank, fun j =>
    if j = 16 then .cross (anyHere 0) else if j = 17 then anyHere 0 else .var (2+j.val))

def outputRoom (o : Bool) (s : Room) := runAt checkZero (result o s)

def outputWord (w : Local) (o : Bool) :=
  ((((made w o).append (wireAt balance)).append (wireAt addWire)).append (wireAt checkZero))

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.Cancel316
