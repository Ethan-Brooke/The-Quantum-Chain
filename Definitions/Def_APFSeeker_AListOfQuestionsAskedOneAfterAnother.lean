/-
name: APFSeeker_AListOfQuestionsAskedOneAfterAnother
title: A list of questions, asked one after another
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (355), Closet branch seeker/355-two-place-receiver-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Request: a question with the answer asked for. tests: the word that asks a list. matchesAll: every answer is right.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Definitions.Def_APFSeeker_TheQuestionsOfTheThreePlaceResultDrawnOnTheTwoOriginalRings
import Theorems.Thm_APFSeeker_any_question_drawn_on_the_three_place_result_is_drawn_form_by_form_on_the_two_original_rings_and_is_asked_there_by_a_word_that_restores_the_whole_room

set_option autoImplicit false

namespace Seeker.Query355

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Prediction312 (respects)

open APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

abbrev Request := Expr × Bool

def tests (a : Form) : List Request → Word Fr gTwo gTwo
  | [] => .nil _
  | q :: tail => (probe a q.1 q.2).append (tests a tail)

def matchesAll (s : Room) (L : List Request) : Prop :=
  ∀ q ∈ L, value (result s.2 q.1) = q.2

end Seeker.Query355
