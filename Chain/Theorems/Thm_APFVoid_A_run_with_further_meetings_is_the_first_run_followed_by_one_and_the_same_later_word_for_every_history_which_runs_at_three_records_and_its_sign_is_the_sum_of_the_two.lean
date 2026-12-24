/-
name: APFVoid_A_run_with_further_meetings_is_the_first_run_followed_by_one_and_the_same_later_word_for_every_history_which_runs_at_three_records_and_its_sign_is_the_sum_of_the_two
title: A run with further meetings is the first run followed by one and the same later word for every history, which runs at three records, and its sign is the sum of the two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bind, zero, advance, combine, full, eachOne, range, factor, run, atThree.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSignOfARunOfMeetingsOnALoadWhetherItIsNoughtAndTheLaterWord
import Theorems.Thm_APFVoid_No_rule_that_goes_by_what_can_follow_at_three_units_can_tell_none_from_one_round_and_among_runs_that_pass_the_four_tests_those_that_lose_no_meeting_met_each_pair_once
import Theorems.Thm_APFVoid_With_every_phase_at_nought_the_reference_is_found_as_far_as_two_and_sixteen_a_round_so_at_four_units_one_question_tells_more_rounds_from_fewer_and_at_three_none_does
import Definitions.Def_APFVoid_WhatCanFollowAWordAtOneBudgetTheFourTestsAndARunThatLosesNoMeeting
import Definitions.Def_APFVoid_TheWordOfANumberOfFullRoundsWithEveryPhaseAtNoughtAndAQuestionOfItsReference

set_option autoImplicit false

noncomputable section

namespace Astra.OpenContact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Complete096 (input)

open Selected096 (tape contact)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem bind (t : Trace) (x y : Family) : read t x y=measured 2 (slots t x y) := by
  have h : ports t x y=JointReading096.observations 2 (slots t x y) := by
    funext way
    ext n
    simp only [ports,JointReading096.observations,Set.mem_ofPred_eq]
    exact exists_congr fun q => (Diagonal096.port t x y _ _ _ q).trans
      (JointReading096.paid _ _ _ _ _).symm
  rw [read,h]; rfl

theorem zero (x y : Family) : read [] x y=0 := by
  rw [bind,JointReading096.decoded 2 four.ge]; rfl

theorem advance (i : Site) (t : Trace) (x y : Family) :
    read (i::t) x y=sign i x y + read t x y := by
  rw [bind,bind,JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge]
  simp only [slots,List.map_cons,List.sum_cons,sign]

theorem combine (p q : Trace) (x y : Family) :
    read (p++q) x y=read p x y+read q x y := by
  induction p with
  | nil => rw [List.nil_append,zero,zero_add]
  | cons i p ih => rw [List.cons_append,advance,advance,ih,add_assoc]

theorem full (i : Site) (x z y w : Phase) :
    sign i [x,z] [y,w]=answer (if i.1 then z else x,if i.2 then w else y) := by
  rcases i with ⟨j,k⟩
  cases j <;> cases k <;> rfl

theorem eachOne (i : Site) (x y : Family) : -1 ≤ sign i x y ∧ sign i x y ≤ 1 := by
  unfold sign unit
  cases contact i (input x y) with
  | none => simp
  | some p => simp only [answer]; split <;> decide

theorem range (p : Trace) (x y : Family) :
    -(p.length:ℤ) ≤ read p x y ∧ read p x y ≤ p.length := by
  induction p with
  | nil => simp [zero]
  | cons i p ih =>
    have k := eachOne i x y
    rw [advance,List.length_cons]; omega

theorem factor (p t : Trace) (x y : Family) :
    finished (p++t) x y=(line t x y).append (tail p x y) := by
  simp only [finished,Diagonal096.present,line,tail,LiveRounds096.append,Word.append_assoc]

theorem run (p t : Trace) (x y : Family) :
    Executes step (tail p x y) (stage t x y) (finalRoom (slots (p++t) x y)) ∧
    charge (tail p x y) ⊆ keys ∧
    Seeker.Persistence307.paid 1
      (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 (by norm_num))
      source ((line t x y).append (tail p x y)) (finalRoom (slots (p++t) x y)) := by
  have go := (Spent096.service (C:=1) le_rfl
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 (by norm_num)) (p++t) x y).2
  rw [factor] at go
  have k := Diagonal096.prefixAt x y t
  obtain ⟨z,pre,rest⟩ := (executes_append step _ _ _ _).mp go.1
  rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ k.1)] at rest
  have cost := go.2.2.2.1
  rw [OccupiedFlight.charge_append] at cost
  refine ⟨rest,?_,go⟩
  intro j hj
  rw [←cost]
  exact Finset.mem_union_right _ hj

theorem atThree (p t u : Trace) (x y : Family) :
    Spent096.same 1 ((line t x y).append (tail p x y)) ((line u x y).append (tail p x y)) := by
  intro g v
  exact FirstRound096.inside x y t u _ v

end Astra.OpenContact096
