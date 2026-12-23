/-
name: APFSeeker_A_making_and_a_reading_at_the_port_of_the_table_leave_a_record_that_stays_and_the_ring_can_then_be_taken_by_either_order_with_the_task_kept
title: A making and a reading at the port of the table leave a record that stays, and the ring can then be taken by either order with the task kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. register_iff, slot_inj, retained: one record for one table.
 2. marked_task, run_response, final_task: the order after it.
note: A making that is refused gives no record of a no. On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWordThatRegistersATableAndThenTakesTheRingByAnOrder
import Theorems.Thm_APFSeeker_At_tick_eighteen_each_of_the_two_tables_of_links_allows_the_making_at_its_own_port_alone_from_a_cut_where_the_ring_still_waits_and_three_units_have_been_paid
import Definitions.Def_APFSeeker_TheCommonCutAtTickEighteenAndAMakingAtEitherPort

set_option autoImplicit false

namespace Ports364

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

open Seeker.Trial142 (flightRun flightCharge carried)

open EchoTiming (launch cut)

/-- No answer is inferred from a failed make. Each link setting has its
    own positive write followed by a native read. -/
theorem register_iff (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a d : Bool) (z : StQ gTwo) :
    Executes stepQO (register k d) (launch (table a) b) z ↔ d = a ∧ z = marked a k := by
  have r := (reached_cut hc b k a).2.2.1
  rw [register,executes_append]
  constructor
  · rintro ⟨v,e,t⟩
    have eq := Seeker.Trial142.uniqueEnd _ e r
    subst v
    rw [ready,choice] at t
    obtain ⟨rfl,j⟩ := t
    exact ⟨rfl,j⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,r,(ready _ _ _).mpr ⟨(choice _ _ _).mpr rfl,rfl⟩⟩

theorem slot_inj (d a : Bool) : slot d = slot a ↔ d = a := by
  cases d <;> cases a <;> decide +kernel

theorem retained (a : Bool) (k : Fin 2) (d : Bool) :
    ((marked a k).1.1.1 (slot d) = true ↔ d = a) ∧
    (Executes stepQO (Word.single (read d)) (marked a k) (marked a k) ↔ d = a) ∧
    (d ≠ a → ¬ runsQO (make d) (marked a k)) := by
  have h : (marked a k).1.1.1 (slot d) = true ↔ d = a := by
    change Function.update (atGate a k).1.1.1 (slot a) true (slot d) = true ↔ _
    by_cases e : d = a
    · subst d
      simp
    · rw [Function.update_of_ne (mt (slot_inj d a).mp e),fresh]
      simp [e]
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · rintro ⟨_,⟨p,_⟩,_⟩
    exact h.mp p
  · intro e
    exact ⟨_,⟨h.mpr e,rfl⟩,rfl⟩
  · intro e
    have ne : port d ≠ port a := fun eq => e ((slot_inj d a).mp
      (congrArg (fun p => TiedGrid.wayRec true (0,0) p true) eq))
    change ¬ TwoWaysGrid.openFirstAt (port d) true
      (TwoWaysGrid.madeFirstF (port a) true (atGate a k).1.1.2)
    rintro ⟨q,t⟩
    rw [TwoWaysGrid.madeFirstF,if_neg ne] at t
    exact t rfl

theorem marked_task (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a : Bool) :
    Seeker.Return.satisfies C (respects hc) ((marked a k).1.1,(marked a k).2) ∧
    (marked a k).2 = (actW (served k) early).2 ∧ uptake (bank (marked a k).2 1) := by
  obtain ⟨_,_,_,_,_,_,m,u,task⟩ := reached_cut hc b k a
  refine ⟨Seeker.Link226.task C (respects hc) _ ((marked a k).1.1,(marked a k).2) task ?_ rfl,m,u⟩
  change Function.update (atGate a k).1.1.1 (slot a) true (TiedGrid.pairRec (0,0) site false) = _
  rw [Function.update_of_ne (by simp [slot,TiedGrid.pairRec,TiedGrid.wayRec])]

theorem run_response (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a d o : Bool) (z : StQ gTwo) :
    Executes stepQO (respond k d o) (launch (table a) b) z ↔ d = a ∧ z = endpoint a k o := by
  have stepRun : Executes stepQO (appendW (offered o)) (marked a k) (endpoint a k o) :=
    EchoTiming.marks (offered o) (actW (served k) early) (marked a k) (marked_task hc b k a).2.1
  rw [respond,executes_append]
  constructor
  · rintro ⟨v,h,t⟩
    obtain ⟨e,rfl⟩ := (register_iff hc b k a d v).mp h
    exact ⟨e,Seeker.Trial142.uniqueEnd _ t stepRun⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(register_iff hc b k _ _ _).mpr ⟨rfl,rfl⟩,stepRun⟩

theorem final_task (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o : Bool) :
    Seeker.Return.satisfies C (respects hc) ((endpoint a k o).1.1,(endpoint a k o).2) := by
  have old := (EchoTiming.linked hc b k o (table a)).2.2.2.2.1
  refine Seeker.Link226.task C (respects hc) _ ((endpoint a k o).1.1,(endpoint a k o).2) old ?_ rfl
  change Function.update (atGate a k).1.1.1 (slot a) true (TiedGrid.pairRec (0,0) site false) = (cut k o).1.1 (TiedGrid.pairRec (0,0) site false)
  rw [Function.update_of_ne (by simp [slot,TiedGrid.pairRec,TiedGrid.wayRec]),EchoTiming.fixed]
  rfl

end Ports364
