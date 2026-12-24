/-
name: APFVoid_Four_yes_or_no_answers_that_reference_and_signal_reach_as_far_are_together_that_each_pair_was_met_once_and_an_order_of_eight_with_no_repeat_side_by_side_meets_each_twice
title: Four yes or no answers that reference and signal reach as far are together that each pair was met once, and an order of eight with no repeat side by side meets each twice
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fourAnswers, contextual, complete, twice, accepted, noRepeat, noInterval: no earlier run of it brings the three noughts.
note: So the first return of the noughts does not by itself give once. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhetherReferenceAndSignalReachAsFarAndAnOrderOfEightMeetings
import Theorems.Thm_APFVoid_Counting_a_meeting_made_twice_as_made_once_can_hold_of_a_reading_that_carries_every_later_nought_only_for_the_empty_history_though_it_holds_of_parallel_calls
import Theorems.Thm_APFVoid_One_round_with_four_waits_and_two_rounds_have_the_same_reference_at_forty_two_and_signals_at_forty_two_and_thirty_eight_so_one_question_at_four_records_tells_them_apart
import Definitions.Def_APFVoid_TheMeetingsOfAHistoryAsMarksSideBySide
import Definitions.Def_APFVoid_RoundsWithWaitsOnTheComparingLoad

set_option autoImplicit false

noncomputable section

namespace Astra.FirstVoid096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

open FirstRound096 (minimal qualifies)

open VoidCounts096 (bank zeroProfile)

open RoundVoid096 (reversals)

theorem fourAnswers (t : Trace) :
    (blank t [0,0] [0,2] ∧ blank t [0,2] [0,0] ∧ blank t [0,2] [0,2] ∧
      blank ([a,a]++t) [0,1] [0,1]) ↔ allOnce t := by
  have k (p : Trace) (x y : Family) :
      blank p x y ↔ measured 2 (slots p x y)=0 := by
    rw [blank,← LevelTrial096.equalsZero,cancels,bind]
  rw [k,k,k]
  rw [blank,← LevelTrial096.equalsZero,← and_assoc,← and_assoc]
  exact (and_congr and_assoc Iff.rfl).trans (RoundVoid096.exactly t)

theorem contextual (s t : Trace) :
    (∀ x y : Family, ∀ p : Trace, blank (p++s) x y ↔ blank (p++t) x y) ↔ s.Perm t := by
  constructor
  · intro h
    apply (VoidCounts096.permuted s t).mp
    funext i p
    exact propext ((LevelTrial096.equalsZero _ _ _).trans
      ((h (bank i.1) (bank i.2) p).trans (LevelTrial096.equalsZero _ _ _).symm))
  · intro h x y p
    have eq : read s x y=read t x y := by
      rw [bind,bind,JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge]
      exact ((h.map (fun i => Selected096.contact i (Complete096.input x y))).map unit).sum_eq
    rw [blank,blank,←LevelTrial096.equalsZero,←LevelTrial096.equalsZero,
      cancels,cancels,combine,combine,eq]

theorem complete (s t : Trace) :
    zeroProfile s=zeroProfile t ↔
    ∀ p : Trace, ∀ x y : Family, ∀ C : NNReal,
      Spent096.same C (finished (p++s) x y) (finished (p++t) x y) := by
  constructor
  · intro eq p x y C
    have h := (VoidCounts096.permuted s t).mp eq
    have z := Complete096.permuted ((h.append_left p).map
      (fun i => Selected096.contact i (Complete096.input x y)))
    intro g u
    exact SameStop096.same (Diagonal096.completes _ _ _) (Diagonal096.completes _ _ _) z C u
  · intro h
    apply (VoidCounts096.permuted s t).mpr
    apply (contextual s t).mp
    intro x y p
    have e : ports (p++s) x y=ports (p++t) x y := by
      funext way
      ext n
      simp only [ports,Set.mem_ofPred_eq]
      exact exists_congr fun q => h p x y 2 _
    rw [blank,blank,e]

theorem twice : ∀ i : Site, interlaced.count i=2 := by
  rintro ⟨x,y⟩; cases x <;> cases y <;> decide +kernel

theorem accepted :
    qualifies interlaced ∧ ¬minimal interlaced ∧
    ∀ x y : Family, InClass 1 gTwo source ⟨gTwo,finished interlaced x y⟩ ∧
      Spent096.same 1 (finished interlaced x y) (finished (visits 1) x y) := by
  refine ⟨⟨?_,(Rounds096.balanced 2 four.ge _).mpr ⟨2,rfl,twice⟩⟩,?_,?_⟩
  · rw [Rounds096.size 2 four.ge]; decide +kernel
  · intro h
    have e := (FirstRound096.criterion interlaced).mp h a
    rw [twice] at e; contradiction
  · intro x y
    exact ⟨(Diagonal096.paid _ _ _ _).mpr three.ge,
      (Spent096.terminal (Diagonal096.completes _ _ _) (Diagonal096.completes _ _ _)
        1 three.ge).mpr (.inl (by rw [three]; norm_num))⟩

theorem noRepeat : ∀ i k : Fin 9, 0<k.val → i.val+2*k.val≤8 →
    (interlaced.drop i.val).take k.val ≠ (interlaced.drop (i.val+k.val)).take k.val := by
  decide +kernel

theorem noInterval (i j : ℕ) (inside : i+j ≤ 8) (lo : 0<j) (hi : j<8) :
    ¬ reversals ((interlaced.drop i).take j) := by
  intro h
  obtain ⟨n,k,r⟩ := (Rounds096.balanced 2 four.ge _).mp h
  have len : interlaced.length=8 := rfl
  rw [List.length_take,List.length_drop,len,min_eq_left (by omega)] at k
  have fourOnly : j=4 := by omega
  have once : n=1 := by omega
  subst j; subst n
  have x := r a
  have y := r b
  have z := r c
  have w := r d
  have miss : ∀ m : Fin 5,
      let l := (interlaced.drop m.val).take 4
      ¬ (l.count a=1 ∧ l.count b=1 ∧ l.count c=1 ∧ l.count d=1) := by decide +kernel
  exact miss ⟨i,by omega⟩ ⟨x,y,z,w⟩

end Astra.FirstVoid096
