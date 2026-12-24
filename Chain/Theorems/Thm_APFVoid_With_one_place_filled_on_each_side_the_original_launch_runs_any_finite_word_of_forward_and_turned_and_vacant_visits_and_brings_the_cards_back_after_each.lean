/-
name: APFVoid_With_one_place_filled_on_each_side_the_original_launch_runs_any_finite_word_of_forward_and_turned_and_vacant_visits_and_brings_the_cards_back_after_each
title: With one place filled on each side the original launch runs any finite word of forward and turned and vacant visits and brings the cards back after each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 start, roll, stepAt, live, endAt, paid, whole.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThreeKindsOfVisitToOneFilledPlaceTheWordTheyAreRunByAndWhatItReads
import Theorems.Thm_APFVoid_If_the_whole_run_is_made_again_on_the_turned_pair_in_place_of_one_meeting_then_any_number_of_rounds_made_alike_in_both_cancels
import Theorems.Thm_APFVoid_With_the_reference_brought_to_thirty_eight_in_both_one_question_of_the_signal_at_forty_tells_two_rounds_from_one_at_four_records_and_nothing_does_at_three
import Definitions.Def_APFVoid_ARunFollowedByAWholeRunOnTheTurnedPair

set_option autoImplicit false

noncomputable section

namespace Astra.Lone096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Reopen096 (Live)

open SingleReturn096 (single turned)

open Sweep096 (back)

open CommonLine096 (spin rise rotate)

open HeldPortGate (applyWire)

open Tap

theorem start : ∃ z, Live beginWord z (back single single) [] := by
  have h := Reopen096.launched single single
  have k := PassBy096.moveOn _ h.2.2.2.1
  have r := Shield096.literal PassBy096.move (Once096.live single single)
  exact ⟨_,Reopen096.next h r.1 (by rw [Reopen096.flipWord,Shield096.free]; exact Finset.empty_subset _)
    ⟨r.2.1.trans h.2.2.1,k.2.2,k.2.1.trans (congrArg PassBy096.swap h.2.2.2.2)⟩⟩

theorem roll {w s t l} (h : Live w s t l) :
    Live (w.append (applyWire spin)) (rise s) (rotate t) l := by
  have k := CommonLine096.readings s
  refine Reopen096.next h ⟨_,⟨trivial,rfl⟩,rfl⟩ CommonLine096.chargeSpin
    ⟨k.2.2.trans h.2.2.1,?_,?_⟩
  · unfold markedHere
    rw [k.2.1]; exact h.2.2.2.1
  · rw [CommonLine096.orbit,h.2.2.2.2]

theorem stepAt {w s l} (h : Live w s (back single single) l) (i : Tap) :
    ∃ z, Live (add w i) z (back single single) (cell i::l) ∧
      NativeGuard096.data z=NativeGuard096.data s := by
  cases i with
  | up => exact AtStop096.keep h a
  | rest => exact AtStop096.keep h b
  | down =>
    obtain ⟨z,k,e⟩ := AtStop096.keep (SingleReturn096.turn h) a
    refine ⟨_,roll (roll (roll k)),?_⟩
    have q := CommonLine096.repeatBits s
    change NativeGuard096.data (rise (rise (rise (rise s))))=NativeGuard096.data s at q
    rw [(CommonLine096.readings _).1,(CommonLine096.readings _).1,
      (CommonLine096.readings _).1,e]
    simpa only [(CommonLine096.readings _).1] using q

theorem live (t : Tape) : ∃ s, Live (play t) s (back single single) (t.map cell) := by
  induction t with
  | nil => exact start
  | cons i t ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k,_⟩ := stepAt h i
    exact ⟨_,k⟩

theorem endAt (t : Tape) : Ends (done t) (t.map cell) := by
  obtain ⟨_,h⟩ := live t
  exact Reopen096.close h

theorem paid (t : Tape) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (done t) (finalRoom (t.map cell)) :=
  ReturnPass096.registered (endAt t)

theorem whole (t : Tape) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,done t⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (endAt t).2 C).trans (and_iff_right ⟨_,(endAt t).1⟩)

end Astra.Lone096
