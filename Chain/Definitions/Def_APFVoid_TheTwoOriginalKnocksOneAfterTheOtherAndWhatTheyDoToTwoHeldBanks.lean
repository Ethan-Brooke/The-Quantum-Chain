/-
name: APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks
title: The two original knocks one after the other and what they do to two held banks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: both, next, onBoth, held, trial, bank. The marks only, with the field left still.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand
import Theorems.Thm_APFVoid_A_rule_that_looks_only_at_the_marks_as_they_stand_picks_one_whole_run_two_such_rules_differ_at_the_fork_and_end_alike_and_the_calculus_also_lets_one_skip_the_meetings
import Theorems.Thm_APFVoid_In_that_run_a_member_and_its_reverse_leave_the_empty_room_for_any_partner_on_either_side_and_two_alike_on_both_sides_give_four_times_the_answer
import Theorems.Thm_APFVoid_After_the_contact_a_knock_of_the_first_bank_leaves_the_stored_ring_where_it_stands_and_a_knock_of_the_second_moves_it_one_step_on

set_option autoImplicit false

noncomputable section

namespace Astra.Banks096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (after nativeWord)

open Seeker.Prepare150 (atPhase advance)

open TwoInputs096 (Phase Pair ready prep)

open JointReading096 (finalRoom)

open EmissionMultiplicity (source kept W)

def both := (nativeWord 0).append (nativeWord 1)

def next (s : Room) := after 1 (after 0 s)

def onBoth (p : Pair) : Pair := (p.1+1,p.2+1)

def held (s : Room) (p : Pair) := atPhase 0 s p.1 ∧ atPhase 1 s p.2

def trial (p : Pair) : ℕ → W
  | 0 => (JointFlight096.route []).append (prep p)
  | n+1 => (trial p n).append both

def bank (p : Pair) (n : ℕ) := next^[n] (ready (finalRoom []) p)

end Astra.Banks096
