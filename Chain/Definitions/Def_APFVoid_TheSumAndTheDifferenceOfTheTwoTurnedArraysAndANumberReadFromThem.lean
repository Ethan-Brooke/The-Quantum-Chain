/-
name: APFVoid_TheSumAndTheDifferenceOfTheTwoTurnedArraysAndANumberReadFromThem
title: The sum and the difference of the two turned arrays, and a number read from them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 plus, minus: a turn of the one with a turn of the other, added, and one less the other. projection: a number with both parts from the sum, or one from each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt
import Theorems.Thm_APFVoid_one_fixed_question_across_the_two_rings_runs_only_at_the_third_stop_and_a_four_heading_reading_keeps_its_answer_exactly_with_the_shared_turn

set_option autoImplicit false

namespace Astra.ReceivedPorts316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets APFSib.TwoSums

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local port runAt see tap takeSlot addSub limbs)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Astra.DutyTrace316 Astra.CommonRead316 Astra.SumKeeper316

open Astra.DutyReaders316 (answers)

open Astra.JointContact316 (contact)

def plus (A : JointM) := knockFirst A + knockSecond A

def minus (A : JointM) := knockFirst A - knockSecond A

/-- Read two coordinates in the one native sum/difference output. -/
def projection (other : Bool) (S D : JointM) : GaussianInt :=
  ⟨S 0 1, if other then -(D 0 1) else S 1 1⟩

end Astra.ReceivedPorts316
