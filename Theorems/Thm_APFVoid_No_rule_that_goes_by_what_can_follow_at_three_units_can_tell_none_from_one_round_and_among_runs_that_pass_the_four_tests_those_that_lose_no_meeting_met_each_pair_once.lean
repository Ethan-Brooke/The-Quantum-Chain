/-
name: APFVoid_No_rule_that_goes_by_what_can_follow_at_three_units_can_tell_none_from_one_round_and_among_runs_that_pass_the_four_tests_those_that_lose_no_meeting_met_each_pair_once
title: No rule that goes by what can follow at three units can tell none from one round, and among runs that pass the four tests those that lose no meeting met each pair once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 oneValue, noStop, inside, oncePass, reduce, criterion: meetings that repeat can be left out in place, with the same price and the same futures.
note: That none can be left out is a premise, and nothing here asks for it. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhatCanFollowAWordAtOneBudgetTheFourTestsAndARunThatLosesNoMeeting
import Theorems.Thm_APFVoid_Every_run_of_any_number_of_meetings_keeps_the_whole_task_at_three_records_and_at_three_units_no_later_word_at_any_meeting_tells_one_number_of_meetings_from_another
import Definitions.Def_APFVoid_WhenTwoWordsLeaveTheSamePaidFutures

set_option autoImplicit false

noncomputable section

namespace Astra.FirstRound096

open APFPaper1.Continuation APFOne

open EmissionMultiplicity (source W)

open Diagonal096 (line finished)

open JointReading096 (Family)

open FourChecks096 (Trace Site a b c d allOnce)

open Rounds096 (test)

open LiveRounds096 (visits three four)

/-- The whole residual class is fixed for a given load at every contact boundary. -/
theorem oneValue (x y : Family) (p q : Trace) :
    future (line p x y)=future (line q x y) := by
  funext u
  exact propext (Spent096.liveTests 1 three.ge (by rw [three]; norm_num) p q x y u.2)

theorem noStop (x y : Family) (decideAt : (WordFrom Fr gTwo → Prop) → Bool) :
    ¬ (decideAt (future (line [] x y))=false ∧
      decideAt (future (line (visits 1) x y))=true) := by
  rw [oneValue x y [] (visits 1)]
  simp

/-- Even inside the next block, each corresponding prefix has the same future.
    The appended prefix can end at any context. -/
theorem inside (x y : Family) (p q : Trace) {g h : Ctx} (v : Word Fr gTwo g) (u : Word Fr g h) :
    InClass 1 gTwo source ⟨h,((line p x y).append v).append u⟩ ↔
    InClass 1 gTwo source ⟨h,((line q x y).append v).append u⟩ := by
  rw [Word.append_assoc,Word.append_assoc]
  exact Spent096.liveTests 1 three.ge (by rw [three]; norm_num) p q x y _

theorem oncePass {t : Trace} (h : allOnce t) : qualifies t ∧ t.length=4 := by
  have k := (FourChecks096.exactTest 2 four.ge t).mpr h
  change FourChecks096.mark 2 t a=4 ∧ _ at k
  have first := Rounds096.size 2 four.ge t
  rw [Rounds096.realizes,k.1] at first
  refine ⟨?_,by omega⟩
  simp only [qualifies,Rounds096.realizes]
  exact ⟨by rw [k.1]; decide,k.2⟩

/-- A qualifying subsequence always exists by deleting repetitions, in place.
    The two executions have equal whole prices and all the same three-key tests. -/
theorem reduce {t : Trace} (h : qualifies t) :
    t.dedup.Sublist t ∧ allOnce t.dedup ∧ qualifies t.dedup ∧
    ∀ x y : Family, Spent096.same 1 (finished t x y) (finished t.dedup x y) := by
  obtain ⟨n,k,r⟩ := (Rounds096.balanced 2 four.ge t).mp h.2
  have live := h.1
  rw [Rounds096.size 2 four.ge] at live
  have once : allOnce t.dedup := by
    intro i
    have hit : i∈t := List.count_pos_iff.mp (by rw [r i]; omega)
    exact List.count_eq_one_of_mem (List.nodup_dedup t) (List.mem_dedup.mpr hit)
  exact ⟨List.dedup_sublist _,once,(oncePass once).1,fun x y =>
    (Spent096.terminal (Diagonal096.completes t x y) (Diagonal096.completes t.dedup x y)
      1 three.ge).mpr (.inl (by rw [three]; norm_num))⟩

theorem criterion (t : Trace) : minimal t ↔ allOnce t := by
  constructor
  · rintro ⟨p,m⟩
    obtain ⟨sub,h,q,_⟩ := reduce p
    rwa [←m _ sub q]
  · intro once
    obtain ⟨go,fourVisits⟩ := oncePass once
    refine ⟨go,?_⟩
    intro s sub q
    obtain ⟨n,k,_⟩ := (Rounds096.balanced 2 four.ge s).mp q.2
    have live := q.1
    rw [Rounds096.size 2 four.ge] at live
    exact sub.eq_of_length_le (by omega)

end Astra.FirstRound096
