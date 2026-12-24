/-
name: APFVoid_With_every_phase_at_nought_the_reference_is_found_as_far_as_two_and_sixteen_a_round_so_at_four_units_one_question_tells_more_rounds_from_fewer_and_at_three_none_does
title: With every phase at nought the reference is found as far as two and sixteen a round, so at four units one question tells more rounds from fewer and at three none does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 count, costs, emptyAtThree, fresh, separates, rounds, unbounded, neutral.
note: The question of the reference costs a fourth record. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordOfANumberOfFullRoundsWithEveryPhaseAtNoughtAndAQuestionOfItsReference
import Theorems.Thm_APFVoid_Every_run_of_any_number_of_meetings_keeps_the_whole_task_at_three_records_and_at_three_units_no_later_word_at_any_meeting_tells_one_number_of_meetings_from_another
import Definitions.Def_APFVoid_WhenTwoWordsLeaveTheSamePaidFutures

set_option autoImplicit false

noncomputable section

namespace Astra.Reach096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open JointReading096 (finalRoom observations Family)

open JointFlight096 (Slot)

open FourChecks096 (Trace a b c d)

open Diagonal096 (slots finished)

open LiveRounds096 (visits number each three four)

open Width096 (port position)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem count (C : NNReal) (ok : 4≤cap C gTwo) (n : ℕ) :
    IsGreatest (port C (visits n)) (2+16*n) := by
  have k := position C ok (visits n)
  rw [number,←Nat.mul_assoc] at k; exact k

theorem costs (n : ℕ) (q : Bool) : (charge (ask n q)).card=1 ∧
    ∀ m, (charge ((endAt m).append (ask n q))).card=4 := by
  constructor
  · change ({_} ∪ (∅ : Finset (Rec gTwo))).card = 1
    rw [Finset.union_empty,Finset.card_singleton]
  · intro m
    have h := TwoRouteCounts096.probeFee [] true (diagonal (n:ℤ)) q
    rw [OccupiedFlight.charge_append,(TwoRouteCounts096.supplied []).2] at h
    unfold endAt
    rw [OccupiedFlight.charge_append,(LiveRounds096.done _ _ m).2.1]
    exact h

theorem emptyAtThree (C : NNReal) (hi : cap C gTwo<4) (t : Trace) : port C t=∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro n ⟨q,yes⟩
  exact (not_le_of_gt hi) (((Diagonal096.port _ _ _ _ _ _ _).mp yes).2)

theorem fresh (n m : ℕ) (q : Bool) :
    InClass 1 gTwo (output m) ⟨gTwo,ask n q⟩ ↔
    InClass 2 gTwo source ⟨gTwo,(endAt m).append (ask n q)⟩ := by
  unfold ask endAt
  rw [Diagonal096.port,and_iff_left four.ge]
  change ((∃ z, Executes step (ask n q) (output m) z) ∧
    ((charge (ask n q)).card:NNReal) ≤ cap 1 gTwo) ↔ _
  rw [(costs n q).1,three,and_iff_left (by norm_num : ((1:ℕ):NNReal) ≤ 3)]
  constructor
  · rintro ⟨_,_,⟨go,_⟩,_⟩; exact go
  · intro h; exact ⟨_,_,⟨h,rfl⟩,rfl⟩

theorem separates {m n : ℕ} (lt : m<n) :
    ∃ q, InClass 1 gTwo (output n) ⟨gTwo,ask (2+16*n) q⟩ ∧
      ¬InClass 1 gTwo (output m) ⟨gTwo,ask (2+16*n) q⟩ ∧
      InClass 2 gTwo source ⟨gTwo,(endAt n).append (ask (2+16*n) q)⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(endAt m).append (ask (2+16*n) q)⟩ := by
  obtain ⟨q,yes⟩ := (count 2 four.ge n).1
  have no : ¬InClass 2 gTwo source ⟨gTwo,(endAt m).append (ask (2+16*n) q)⟩ := by
    intro go
    have e := (count 2 four.ge m).2 (show 2+16*n ∈ port 2 (visits m) from ⟨q,go⟩)
    omega
  exact ⟨q,(fresh _ _ q).mpr yes,mt (fresh _ _ q).mp no,yes,no⟩

theorem rounds (C : NNReal) (lo : 3≤cap C gTwo) (m n : ℕ) :
    Spent096.same C (endAt m) (endAt n) ↔ cap C gTwo<4 ∨ m=n := by
  rw [endAt,endAt,Spent096.terminal (Diagonal096.completes _ _ _) (Diagonal096.completes _ _ _) C lo]
  apply or_congr_right
  constructor
  · intro eq
    change output m=output n at eq
    rcases lt_trichotomy m n with h | h | h
    · obtain ⟨_,p,r,_⟩ := separates h; rw [eq] at r; exact (r p).elim
    · exact h
    · obtain ⟨_,p,r,_⟩ := separates h; rw [eq] at p; exact (r p).elim
  · rintro rfl; rfl

theorem unbounded (N : ℕ) :
    ∃ n : ℕ, N<2+16*n ∧ InClass 1 gTwo source ⟨gTwo,endAt n⟩ ∧
      Spent096.same 1 (endAt 1) (endAt n) ∧ IsGreatest (port 2 (visits n)) (2+16*n) ∧
      Rounds096.test 2 (visits n) a ≠ 0 ∧ Rounds096.test 2 (visits n) b=0 ∧
      Rounds096.test 2 (visits n) c=0 ∧ Rounds096.test 2 (visits n) d=0 := by
  refine ⟨N+1,by omega,(LiveRounds096.done _ _ _).1,
    (rounds 1 three.ge _ _).mpr (.inl (by rw [three]; norm_num)),count 2 four.ge _,?_,
    (Rounds096.balanced 2 four.ge _).mpr ⟨_,number _,each _⟩⟩
  rw [Rounds096.size 2 four.ge,number]
  omega

theorem neutral {w : W} {l : List Slot} (endOf : SameStop096.Ends w l) (n : ℕ) :
    InClass 1 gTwo source ⟨gTwo,SameStop096.coast w n⟩ ∧
    Spent096.same 1 w (SameStop096.coast w n) ∧
    IsGreatest (observations 2 (List.replicate n none ++ l) true) (2+4*(n+l.length)) := by
  have k := SameStop096.coasts endOf n
  refine ⟨(Banks096.price k.2 _).mpr ⟨⟨_,k.1⟩,three.ge⟩,
    (Spent096.terminal endOf k 1 three.ge).mpr (.inl (by rw [three]; norm_num)),?_⟩
  have add : (List.replicate n (none : Slot) ++ l).length = n+l.length := by simp
  rw [←add]
  simpa only [if_true,RailReference096.reference,List.length_map]
    using JointReading096.last 2 four.ge (List.replicate n none ++ l) true

end Astra.Reach096
