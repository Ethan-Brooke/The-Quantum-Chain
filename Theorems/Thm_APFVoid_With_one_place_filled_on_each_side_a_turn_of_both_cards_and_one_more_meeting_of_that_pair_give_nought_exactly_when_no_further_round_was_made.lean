/-
name: APFVoid_With_one_place_filled_on_each_side_a_turn_of_both_cards_and_one_more_meeting_of_that_pair_give_nought_exactly_when_no_further_round_was_made
title: With one place filled on each side, a turn of both cards and one more meeting of that pair give nought exactly when no further round was made
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 turn, trial, paid, amount, unitAt, equivalent, noFurther, control: what is over is the number of rounds less one.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLoadOfOnePlaceOnEachSideItsTurnedFormAndTheTestOfOneMoreMeeting
import Theorems.Thm_APFVoid_With_the_three_reversal_noughts_the_fourth_holds_exactly_when_some_load_gives_the_answer_of_a_single_meeting_of_the_first_pair_so_a_doubled_run_may_be_undone_and_miss_it
import Theorems.Thm_APFVoid_With_the_stop_check_passed_before_and_after_every_further_meeting_and_no_card_moved_a_run_can_still_make_four_more_meetings_and_fail_the_fourth_nought
import Definitions.Def_APFVoid_FurtherMeetingsMadeAtThePassedStopWithTheCheckPutBeforeAndAfterEach

set_option autoImplicit false

noncomputable section

namespace Astra.SingleReturn096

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

open OpenContact096 (read)

open LevelTrial096 (portsOf load)

open ReturnPass096 (blank)

open Reopen096 (Live)

open Sweep096 (back)

open AtStop096 (endAt base)

open CommonLine096 (spin rise)

open HeldPortGate (applyWire)

theorem turn {w s l} (h : Live w s (back single single) l) :
    Live (w.append (applyWire spin)) (rise s) (back turned turned) l := by
  have k := CommonLine096.readings s
  refine Reopen096.next h ⟨_,⟨trivial,rfl⟩,rfl⟩ CommonLine096.chargeSpin
    ⟨k.2.2.trans h.2.2.1,?_,?_⟩
  · unfold markedHere
    rw [k.2.1]; exact h.2.2.2.1
  · rw [CommonLine096.orbit,h.2.2.2.2]; rfl

theorem trial {p e} (h : Pass (input single single) p e) (t : Trace) :
    Ends (test p t) (result t) := by
  obtain ⟨_,k,_,_⟩ := AtStop096.accepted h t
  obtain ⟨_,r,_⟩ := AtStop096.keep (turn k) a
  exact Reopen096.close r

theorem paid {p e} (h : Pass (input single single) p e) (t : Trace) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (test p t) (finalRoom (result t)) :=
  ReturnPass096.registered (trial h t)

theorem amount (t : Trace) :
    measured 2 (result t) = read (t++block) [0] [0] - 1 := by
  rw [result,OpenContact096.bind,JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge,
    List.map_cons,List.sum_cons]
  have one : unit (some (1,1)) = -1 := TwoInputs096.calibration.2.2.2
  rw [one]; unfold single; omega

theorem unitAt {p e} (h : Pass (input single single) p e) (t : Trace) :
    blank (test p t) ↔ read (t++block) [0] [0]=read [a] [0] [0] := by
  have k := LevelTrial096.edges (trial h t)
  have r := k.2.2
  have pos : read [a] [0] [0]=1 := by rw [UnitVoid096.atOne]; rfl
  rw [amount] at r
  rw [blank,k.1.csSup_eq,k.2.1.csSup_eq,pos]
  omega

theorem equivalent {p q e f}
    (hp : Pass (input single single) p e) (hq : Pass (input load load) q f)
    {t : Trace} (rev : RoundVoid096.reversals (t++block)) :
    blank (test p t) ↔ blank (endAt load load q ([a,a]++t)) := by
  rw [unitAt hp,←UnitVoid096.calibrated rev,AtStop096.value hq,List.append_assoc]
  rfl

theorem noFurther {p e} (h : Pass (input single single) p e)
    {t : Trace} (rev : RoundVoid096.reversals (t++block)) :
    blank (test p t) ↔ t=[] := by
  have same : RoundVoid096.check (t++block) ↔ allOnce (t++block) :=
    (and_iff_right rev).symm.trans (RoundVoid096.exactly _)
  rw [unitAt h,←UnitVoid096.calibrated rev,same]
  constructor
  · intro once
    have k := (FirstRound096.oncePass once).2
    rw [List.length_append,show block.length=4 by rfl] at k
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    exact LiveRounds096.each 1

theorem control {p e} (h : Pass (input single single) p e) :
    blank (test p []) ∧ ¬blank (test p block) ∧
    Spent096.same 1 (test p []) (test p block) := by
  rw [unitAt h,unitAt h,UnitVoid096.atOne,UnitVoid096.atOne,UnitVoid096.atOne]
  exact ⟨by decide +kernel,by decide +kernel,
    (Spent096.terminal (trial h []) (trial h block) 1 three.ge).mpr (.inl (by rw [three]; norm_num))⟩

end Astra.SingleReturn096
