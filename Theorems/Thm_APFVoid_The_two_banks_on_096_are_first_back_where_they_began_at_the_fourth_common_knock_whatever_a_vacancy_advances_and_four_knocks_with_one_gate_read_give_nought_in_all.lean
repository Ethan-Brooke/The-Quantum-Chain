/-
name: APFVoid_The_two_banks_on_096_are_first_back_where_they_began_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_four_knocks_with_one_gate_read_give_nought_in_all
title: The two banks on 096 are first back where they began at the fourth common knock, whatever a vacancy advances, and four knocks with one gate read give nought in all
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 first, loops, finished, paid, visitsEq, sameSignal, zero, cancellation, distinguish.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourCommonKnocksWithTheirResponsesAndTheVisitsThatTheyMake
import Theorems.Thm_APFVoid_With_each_response_read_off_the_two_banks_as_they_stand_the_common_knock_on_096_has_one_response_that_is_allowed_at_each_step_and_any_number_of_steps_can_be_run
import Theorems.Thm_APFVoid_Whatever_a_vacancy_advances_two_families_exchanged_on_096_give_one_signed_count_in_every_order_and_the_same_answers_at_three_epsilon_and_at_four_the_edges_tell_it
import Definitions.Def_APFVoid_AResponseToTheBanksAsTheyStandAfterTheCommonKnockAndTheWalkOfSuchResponses
import Definitions.Def_APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList

set_option autoImplicit false

noncomputable section

namespace Astra.Return053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open Flight053 (aligned field post)

open Pulse053 (Sensor phase tape walk sample)

open Exchange053 (expand)

open Width053 (ref sig)

open Written096 (markedHere)

theorem first (p : Pair) : phase p 4=p ∧ phase p 1≠p ∧ phase p 2≠p ∧ phase p 3≠p := by
  rcases p with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem loops (p : Pair) (f : Sensor) (k : ℕ) :
    ∃ s, Seeker.Persistence307.paid 1 Reopen096.hr source (walk p f k 4) s ∧
      held s p ∧ markedHere s ∧ s.1=(finalRoom (tape p f k 4)).1 := by
  obtain ⟨c,s,e,h,r,g⟩ := Pulse053.run p f k 4
  rw [(first p).1] at h
  have a : s.1=(finalRoom (tape p f k 4)).1 := by
    apply (Flight053.ordinary _ _).mp
    unfold aligned field at *
    rw [OriginalBoth096.fieldBack] at g
    exact g
  exact ⟨s,Seeker.Persistence307.budget le_rfl _ e (Spent096.task a (r (by decide)) _ _) c,
    h,r (by decide),a⟩

theorem finished (p : Pair) (f : Sensor) (k : ℕ) : Ends (endAt p f k) (tape p f k 4) := by
  obtain ⟨s,h,_,_,a⟩ := loops p f k
  have d := HeldRoute096.cleanRun s
  have j : (s.1,kept.2)=finalRoom (tape p f k 4) :=
    Prod.ext a (ContactRun096.booked _).symm
  rw [j] at d
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,d⟩,
    by rw [endAt,charge_append,(Pulse053.run p f k 4).1,Finset.union_eq_left.mpr Banks096.cleanFee]⟩

theorem paid (p : Pair) (f : Sensor) (k : ℕ) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (endAt p f k) (finalRoom (tape p f k 4)) :=
  ReturnPass096.registered (finished p f k)

theorem visitsEq (p : Pair) (f : Sensor) (k : ℕ) :
    tape p f k 4=expand k (visits p f) := rfl

theorem sameSignal (p : Pair) (f : Sensor) (k : ℕ) :
    (sig (endAt p f k):ℤ)=(ref (endAt p f k):ℤ)+2*measured 2 (visits p f) := by
  have h := (Width053.readout (finished p f k)).2
  rwa [visitsEq,Width053.value] at h

theorem zero (p : Pair) :
    measured 2 (visits p liveGate)=0 ∧ Width053.blanks (visits p liveGate)=2 := by
  rw [JointReading096.decoded 2 four.ge]
  rcases p with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem cancellation (p : Pair) (k : ℕ) :
    ref (endAt p liveGate k)=10+8*k ∧ sig (endAt p liveGate k)=10+8*k := by
  have h := (Width053.readout (finished p liveGate k)).1
  have u := Width053.count k (visits p liveGate)
  have v := sameSignal p liveGate k
  rw [visitsEq] at h
  rw [(zero p).2,show (visits p liveGate).length=4 from rfl] at u
  rw [(zero p).1] at v
  omega

theorem distinguish (p : Pair) (k j : ℕ) :
    point 1 (endAt p liveGate k)=point 1 (endAt p liveGate j) ∧
    (point 2 (endAt p liveGate k)=point 2 (endAt p liveGate j) ↔ k=j) := by
  have a := finished p liveGate k
  have b := finished p liveGate j
  refine ⟨Width053.sameThree a b,?_,fun h => by rw [h]⟩
  intro e
  have r := (Width053.readout a).1
  rw [((Width053.sameFour a b).mp e).1,←(Width053.readout b).1,
    (cancellation p k).1,(cancellation p j).1] at r
  omega

end Astra.Return053
