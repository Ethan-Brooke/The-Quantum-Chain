/-
name: APFVoid_The_original_directed_run_of_meetings_can_be_said_without_its_clearing_and_when_its_stop_test_passes_each_pair_has_been_met_once_and_the_cards_lie_the_other_way_round
title: The original directed run of meetings can be said without its clearing, and when its stop test passes each pair has been met once and the cards lie the other way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 stable, atEnd, original, fee, marks, beforeClean, sweep.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMeetingsOfARunBeforeItsClearingAndTheCardsTheOtherWayRound
import Theorems.Thm_APFVoid_Four_yes_or_no_answers_that_reference_and_signal_reach_as_far_are_together_that_each_pair_was_met_once_and_an_order_of_eight_with_no_repeat_side_by_side_meets_each_twice
import Theorems.Thm_APFVoid_A_rule_that_looks_only_at_the_marks_as_they_stand_picks_one_whole_run_two_such_rules_differ_at_the_fork_and_end_alike_and_the_calculus_also_lets_one_skip_the_meetings
import Definitions.Def_APFVoid_WhetherReferenceAndSignalReachAsFarAndAnOrderOfEightMeetings
import Definitions.Def_APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand

set_option autoImplicit false

noncomputable section

namespace Astra.Sweep096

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

open ContactRun096 (stepWord moved)

open Crossings096 (face)

open MeetAll096 (stack)

theorem stable (t : Line) (i : Line096.Edge) (h : enabled t i=true) :
    ordered (Line096.swap t i)=ordered t := by
  rcases t with ⟨p,q,r,s⟩
  cases i <;> cases p <;> cases q <;> cases r <;> cases s <;>
    first | rfl | contradiction

theorem atEnd (t : Line) (h : stop t=true) : Line096.four t=ordered t := by
  rcases t with ⟨p,q,r,s⟩
  cases p <;> cases q <;> cases r <;> cases s <;> first | rfl | contradiction

theorem original (p : List Try) :
    (path p).append finish=MeetAll096.actions p := by
  induction p with
  | nil => rfl
  | cons u p ih => rw [path,Word.append_assoc,ih,MeetAll096.actions]

theorem fee (p : List Try) : charge (path p) ⊆ keys := by
  induction p with
  | nil => exact Finset.empty_subset _
  | cons u p ih =>
    rw [path,charge_append]; exact Finset.union_subset (ContactRun096.stepFee _) ih

theorem marks (s : Room) (u : Try) (h : permits (tab s) u=true) :
    markedHere (moved s u) := by
  have e := (Selected096.fly (Line096.waitFor u.2) (LineWire096.put s u) s rfl).2
  unfold markedHere moved
  rw [e]
  intro i
  exact (NativeGuard096.reads (LineWire096.test u) s).trans h

theorem beforeClean {t : Line} {p : List Try} {e : MeetAll096.Visits}
    (h : Pass t p e) {s : Room} {l : List Slot} (cut : Cut s t l) :
    ∃ z, Executes step (path p) s z ∧
      z.1=(finalRoom (stack e l)).1 ∧ markedHere z ∧
      Line096.four (tab z)=ordered t ∧ stop (tab z)=true := by
  induction h generalizing s l with
  | finish t quiet =>
    refine ⟨s,rfl,cut.1,cut.2.1,?_,?_⟩
    · rw [cut.2.2]; exact atEnd t quiet
    · rw [cut.2.2]; exact quiet
  | next t i en rest ih =>
    let u : Try := (i,arm (obs (pair t i)))
    have yes : permits (tab s) u=true := by simp [u,permits,cut.2.2,en]
    have g : (moved s u).1=(finalRoom (obs (pair t i)::l)).1 := by
      simpa only [u,cut.2.2] using ContactRun096.field s l cut.1 i
    have b : tab (moved s u)=Line096.swap t i := by rw [ContactRun096.carry,cut.2.2]
    obtain ⟨z,k,j,m,d,q⟩ := ih (s:=moved s u) (l:=obs (pair t i)::l) ⟨g,marks s u yes,b⟩
    refine ⟨z,(executes_append step (stepWord u) _ _ _).mpr
      ⟨_,(ContactRun096.exec _ _ _).mpr ⟨yes,rfl⟩,k⟩,?_,m,d.trans (stable t i en),q⟩
    simpa [stack] using j

theorem sweep {x y : Family} {p : List Try} {e : MeetAll096.Visits}
    (h : Pass (input x y) p e) {s : Room} {l : List Slot} (cut : Cut s (input x y) l) :
    ∃ z, Executes step (path p) s z ∧ Cut z (back x y) (slots block x y ++ l) := by
  obtain ⟨z,k,j,m,d,_⟩ := beforeClean h cut
  obtain ⟨a,_⟩ := Line096.allFour x[0]? x[1]? y[0]? y[1]? h
  have perm : (slots block x y ++ l).Perm (stack e l) :=
    ((a.trans (List.reverse_perm e).symm).map obs).append_right l
  refine ⟨z,k,j.trans (congrArg Prod.fst (Complete096.permuted perm).symm),m,?_⟩
  have inject (t u : Line) : Line096.four t=Line096.four u → t=u := by
    cases t; cases u; simp [Line096.four]
  exact inject _ _ d

end Astra.Sweep096
