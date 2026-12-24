/-
name: APFVoid_On_096_a_run_that_tests_whether_the_first_bank_is_home_first_passes_at_the_fourth_knock_and_gives_nought_one_or_minus_one_by_the_start_of_the_second_the_task_whole
title: On 096 a run that tests whether the first bank is home first passes at the fourth knock and gives nought, one or minus one by the start of the second, the task whole
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 each, firstHit, done, task, panel, table, samePosition.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunThatReadsTwoGatesAndThenTestsWhetherTheFirstBankIsHome
import Theorems.Thm_APFVoid_No_one_word_on_096_gives_two_loads_of_opposite_sign_their_two_counts_while_of_the_responses_offered_at_each_common_knock_just_one_can_be_run
import Theorems.Thm_APFVoid_The_full_answers_at_three_epsilon_on_096_first_come_back_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_at_four_epsilon_two_advances_are_told_apart
import Definitions.Def_APFVoid_ATestThatTheTwoBanksAreBackWhereTheyBegan

set_option autoImplicit false

noncomputable section

namespace Astra.AtHome053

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

open Pulse053 (phase walk tape)

open ReadTurn096 (askFor)

open Return053 (visits)

open Width053 (ref sig blanks)

open Seeker.Interface149 (eight)

open Written096 (markedHere)

theorem each (p : Pair) (k n : ℕ) :
    ∃ s, Seeker.Persistence307.paid 1 Reopen096.hr source (walk p sensor k n) s ∧
      held s (phase p n) := by
  obtain ⟨c,s,e,h,r,g⟩ := Pulse053.run p sensor k n
  have drawn : markedHere s := by
    cases n with
    | zero =>
      have x := (Banks096.turns p 0).1
      change Executes step (Banks096.trial p 0) source s at e
      rw [(Seeker.Pair083.reached83 _ e).symm.trans (Seeker.Pair083.reached83 _ x)]
      exact Live053.listed p
    | succ n => exact r (Nat.zero_lt_succ n)
  refine ⟨s,Seeker.Persistence307.budget le_rfl _ e ?_ c,h⟩
  have pair : s.1.1 (TiedGrid.pairRec (0,0) TicksBeforePair.site false)=true := by
    unfold Flight053.aligned at g
    rw [g];rfl
  have sides (i) : (dMarksTwo i).val s=true := by
    change (LawsOfForm.value (s.2.1 i) || _) = true
    rw [drawn i];rfl
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hv with eq | more
  · subst v; exact pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp more
    exact sides i

theorem firstHit (y : Phase) (k n : ℕ) (lo : 0<n) (hi : n≤4) :
    InClass 1 gTwo source ⟨gTwo,(walk (0,y) sensor k n).append halt⟩ ↔ n=4 := by
  obtain ⟨c,s,e,h,_⟩ := Pulse053.run (0,y) sensor k n
  have a : Between096.Start (walk (0,y) sensor k n) s (phase (0,y) n) := ⟨e,c,h⟩
  rw [halt,Between096.question a home 1,and_iff_left three.ge]
  interval_cases n <;> fin_cases y <;> decide +kernel

theorem done (y : Phase) (k : ℕ) : Ends (trial y k) (tape (0,y) sensor k 4) := by
  obtain ⟨s,e,h,_,g⟩ := Return053.loops (0,y) sensor k
  let t := fun d => home (ReadTurn096.phases d)==true
  have yep : t (data s)=true := by
    change (home (ReadTurn096.read s)==true)=true
    rw [ReadTurn096.fromHeld _ _ h];rfl
  have a : Executes step halt s (NativeGuard096.output t id s) :=
    (NativeGuard096.law _ _ _ _).mpr ⟨yep,rfl⟩
  have b := HeldRoute096.cleanRun (NativeGuard096.output t id s)
  rw [(NativeGuard096.writes _ _ _).2,g,←ContactRun096.booked (tape (0,y) sensor k 4)] at b
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,e.1,a⟩,b⟩,?_⟩
  rw [trial,charge_append,charge_append,(Pulse053.run _ _ _ _).1,
    Finset.union_eq_left.mpr (show charge halt ⊆ keys from NativeGuard096.fee t id),
    Finset.union_eq_left.mpr Banks096.cleanFee]

theorem task (y : Phase) (k : ℕ) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (trial y k)
      (finalRoom (tape (0,y) sensor k 4)) := ReturnPass096.registered (done y k)

theorem panel (y : Phase) :
    (measured 2 (visits (0,y) sensor),blanks (visits (0,y) sensor))=
      if y=0 ∨ y=1 then (0,2) else if y=2 then (-1,3) else (1,3) := by
  rw [JointReading096.decoded 2 four.ge]
  fin_cases y <;> decide +kernel

theorem table (k : ℕ) :
    ref (trial 0 k)=10+8*k ∧ sig (trial 0 k)=10+8*k ∧
    ref (trial 2 k)=6+12*k ∧ sig (trial 2 k)=4+12*k ∧
    ref (trial 3 k)=6+12*k ∧ sig (trial 3 k)=8+12*k := by
  have atY (y : Phase) :
      ref (trial y k)+4*blanks (visits (0,y) sensor)=18+4*k*blanks (visits (0,y) sensor) ∧
      (sig (trial y k):ℤ)=ref (trial y k)+2*measured 2 (visits (0,y) sensor) := by
    obtain ⟨i,j⟩ := Width053.readout (done y k)
    rw [Return053.visitsEq] at i j
    rw [Width053.value] at j
    have w := Width053.count k (visits (0,y) sensor)
    rw [show (visits (0,y) sensor).length=4 from rfl] at w
    refine ⟨?_,j⟩
    rw [i,Nat.mul_assoc];omega
  have a := atY 0
  have b := atY 2
  have c := atY 3
  have d := panel 0
  have e := panel 2
  have f := panel 3
  norm_num [Fin.ext_iff] at d
  norm_num [Fin.ext_iff] at e f
  rw [d.1,d.2] at a
  rw [e.1,e.2] at b
  rw [f.1,f.2] at c
  omega

theorem samePosition (k : ℕ) :
    ref (trial 0 k)=ref (trial 2 k) ↔ k=1 := by
  rw [(table k).1,(table k).2.2.1];omega

end Astra.AtHome053
