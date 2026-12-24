/-
name: APFVoid_With_each_response_read_off_the_two_banks_as_they_stand_the_common_knock_on_096_has_one_response_that_is_allowed_at_each_step_and_any_number_of_steps_can_be_run
title: With each response read off the two banks as they stand, the common knock on 096 has one response that is allowed at each step, and any number of steps can be run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fee, preserve, only, next, run.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AResponseToTheBanksAsTheyStandAfterTheCommonKnockAndTheWalkOfSuchResponses
import Theorems.Thm_APFVoid_On_096_a_visit_with_neutral_advances_for_a_vacancy_can_be_made_after_any_number_of_common_knocks_of_the_field_and_a_list_of_visits_is_delivered_with_no_key_added
import Definitions.Def_APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock

set_option autoImplicit false

noncomputable section

namespace Astra.Pulse053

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

open Flight053 (due post path aligned field)

open ReadTurn096 (phases fromHeld)

open Seeker.Past245 (coupled spinCost)

open OriginalBoth096 (body)

open NativeGuard096 (Data ask law output)

open Written096 (markedHere)

theorem fee (f : Sensor) (k : ℕ) (b : Option Bool) : charge (pulse f k b) ⊆ keys := by
  rw [pulse,charge_append,charge_append,Flight053.fee,Finset.union_empty]
  exact Finset.union_subset spinCost (NativeGuard096.fee _ _)

theorem preserve {s z : Room} {p : Pair} (h : held s p) (e : data z=data s) :
    held z p := by
  have g (i : Fin 2) : Seeker.Domain089.context89 z.2 i=Seeker.Domain089.context89 s.2 i := by
    apply Prod.ext
    · fin_cases i
      · exact congrFun e 0
      · exact congrFun e 9
    · funext j
      exact (Seeker.Timed150.rawGate i j z).symm.trans ((congrFun e _).trans (Seeker.Timed150.rawGate i j s))
  exact ⟨(g 0).trans h.1,(g 1).trans h.2⟩

theorem only {s z : Room} {p : Pair} {f : Sensor} {k : ℕ} {b : Option Bool}
    (h : held s p) (e : Executes step (pulse f k b) s z) :
    b=Line096.arm (sample f (onBoth p)) := by
  obtain ⟨v,w,_⟩ := (executes_append step _ _ _ _).mp e
  obtain ⟨r,t,u⟩ := (executes_append step _ _ _ _).mp w
  have m := OriginalBoth096.moves _ _ h
  rw [(Seeker.Pair083.reached83 _ t).symm.trans (Seeker.Pair083.reached83 _ m.1)] at u
  have yes := (law _ _ _ _).mp u
  have a : Line096.arm (sample f (ReadTurn096.read (body s)))=b := beq_iff_eq.mp yes.1
  rw [fromHeld _ _ m.2.1] at a
  exact a.symm

theorem next {s : Room} {p : Pair} {m : ℕ} {l : List Slot}
    (h : held s p) (g : aligned s m l) (f : Sensor) (k : ℕ) :
    let a := sample f (onBoth p)
    ∃ z, Executes step (pulse f k (Line096.arm a)) s z ∧ held z (onBoth p) ∧
      markedHere z ∧ aligned z (m+1) (post k a++l) := by
  intro a
  let t := guard f (Line096.arm a)
  let v := output t id (body s)
  have u := OriginalBoth096.moves s p h
  have yes : t (data (body s))=true := by
    change (Line096.arm (sample f (ReadTurn096.read (body s)))==Line096.arm a)=true
    rw [fromHeld _ _ u.2.1]
    exact beq_self_eq_true _
  have ev : Executes step (ask t id) (body s) v := (law _ _ _ _).mpr ⟨yes,rfl⟩
  have gv : aligned v (m+1) l := by
    unfold aligned at *
    rw [show v.1=(body s).1 from (NativeGuard096.writes t id _).2]
    change (s.1.1,turnField s.1.2)=_
    rw [g,field,field,Function.iterate_succ_apply']
  obtain ⟨z,r,x,j⟩ := Flight053.run gv (post k a)
  rw [Flight053.tagged] at r
  refine ⟨z,(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,u.1,ev⟩,r⟩,preserve u.2.1 ?_,?_,j⟩
  · unfold data
    rw [x]
    exact (NativeGuard096.writes t id _).1
  · intro i
    rw [x]
    exact (NativeGuard096.reads t _).trans yes

theorem run (p : Pair) (f : Sensor) (k n : ℕ) :
    charge (walk p f k n)=keys ∧ ∃ s,
      Executes step (walk p f k n) source s ∧ held s (phase p n) ∧
      (0<n → markedHere s) ∧ aligned s n (tape p f k n) := by
  induction n with
  | zero =>
    have r := Banks096.turns p 0
    exact ⟨r.2.1,_,r.1,r.2.2.2,by simp,(Flight053.ordinary _ _).mpr r.2.2.1⟩
  | succ n ih =>
    obtain ⟨c,s,x,y,_,z⟩ := ih
    obtain ⟨v,e,h,t,b⟩ := next y z f k
    have d : phase p (n+1)=onBoth (phase p n) := Function.iterate_succ_apply' _ _ _
    rw [walk,charge_append,c,Finset.union_eq_left.mpr (fee _ _ _),tape,d]
    exact ⟨rfl,v,(executes_append step _ _ _ _).mpr ⟨_,x,e⟩,h,fun _ => t,b⟩

end Astra.Pulse053
