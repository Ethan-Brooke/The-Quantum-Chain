/-
name: APFSeeker_Registering_the_table_taking_the_ring_by_either_order_and_asking_at_gate_three_come_to_four_units_in_all_and_everything_later_is_billed_with_them
title: Registering the table, taking the ring by either order and asking at gate three come to four units in all, and everything later is billed with them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. costs, admission: each word is allowed exactly at the right port with room for four.
 2. later, gate: later words, and the question.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_A_making_and_a_reading_at_the_port_of_the_table_leave_a_record_that_stays_and_the_ring_can_then_be_taken_by_either_order_with_the_task_kept
import Definitions.Def_APFSeeker_TheWordThatRegistersATableAndThenTakesTheRingByAnOrder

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

theorem costs (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (d o : Bool) :
    charge (register k d) = spent d ∧
    charge (respond k d o) = spent d ∧
    charge ((respond k d o).append screen) = spent d ∧
    (∀ ε, bill86 ε (register k d) = 4*ε ∧ bill86 ε (respond k d o) = 4*ε ∧
      bill86 ε ((respond k d o).append screen) = 4*ε) := by
  have initial := (reached_cut hc b k d).2.2.2.1
  have i : charge (register k d) = spent d := by
    rw [register,charge_append,initial,(price d).1,Finset.union_comm,Finset.singleton_union]
    rfl
  have j : charge (respond k d o) = spent d := by
    rw [respond,charge_append,i,suffix_empty,Finset.union_empty]
  have sub : charge screen ⊆ spent d :=
    Finset.Subset.trans (cellTestKeys90 13) (Finset.subset_insert _ _)
  have r : charge ((respond k d o).append screen) = spent d := by
    rw [charge_append,j,Finset.union_eq_left.mpr sub]
  refine ⟨i,j,r,?_⟩
  intro ε
  change ε * calibration gTwo (charge _) = _ ∧ ε * calibration gTwo (charge _) = _ ∧
    ε * calibration gTwo (charge _) = _
  rw [i,j,r,(price d).2.2,mul_comm]
  exact ⟨rfl,rfl,rfl⟩

theorem admission (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a d o : Bool) :
    (InClassQO C gTwo (launch (table a) b) ⟨gTwo,register k d⟩ ↔ d = a ∧ 4 ≤ cap C gTwo) ∧
    (InClassQO C gTwo (launch (table a) b) ⟨gTwo,respond k d o⟩ ↔ d = a ∧ 4 ≤ cap C gTwo) := by
  obtain ⟨r,j,_⟩ := costs hc b k d o
  constructor
  · change ((∃ z, Executes stepQO (register k d) _ z) ∧
        calibration gTwo (charge (register k d)) ≤ _) ↔ _
    rw [r,(price d).2.2]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun ⟨z,e⟩ => ((register_iff hc b k a d z).mp e).1,
      fun h => ⟨_,(register_iff hc b k a d _).mpr ⟨h,rfl⟩⟩⟩
  · change ((∃ z, Executes stepQO (respond k d o) _ z) ∧
        calibration gTwo (charge (respond k d o)) ≤ _) ↔ _
    rw [j,(price d).2.2]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun ⟨z,e⟩ => ((run_response hc b k a d o z).mp e).1,
      fun h => ⟨_,(run_response hc b k a d o _).mpr ⟨h,rfl⟩⟩⟩

theorem later (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o : Bool)
    {t : Ctx} (v : Word Fr gTwo t) :
    InClassQO C gTwo (launch (table a) b) ⟨t,(respond k a o).append v⟩ ↔
    (∃ z, Executes stepQO v (endpoint a k o) z) ∧
      calibration gTwo (spent a ∪ charge v) ≤ cap C gTwo := by
  have e := (run_response hc b k a a o _).mpr ⟨rfl,rfl⟩
  rw [Seeker.Trial142.suffix C _ e v,(costs hc b k a o).2.1]

theorem gate (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o : Bool) :
    InClassQO C gTwo (launch (table a) b) ⟨gTwo,(respond k a o).append screen⟩ ↔
      answer C (start site b named83) (EchoTiming.order k o) ∧ 4 ≤ cap C gTwo := by
  have h := (costs hc b k a o).2.2.1
  rw [charge_append,(costs hc b k a o).2.1] at h
  rw [later hc b k a o screen,EchoTiming.screen_run,h,(price a).2.2,
      (Blank362.reading ((EchoTiming.both hc b k).1 o)).1]
  rfl

end Ports364
