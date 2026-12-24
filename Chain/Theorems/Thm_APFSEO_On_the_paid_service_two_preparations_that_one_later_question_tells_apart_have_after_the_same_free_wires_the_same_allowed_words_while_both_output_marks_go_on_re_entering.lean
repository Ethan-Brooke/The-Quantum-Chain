/-
name: APFSEO_On_the_paid_service_two_preparations_that_one_later_question_tells_apart_have_after_the_same_free_wires_the_same_allowed_words_while_both_output_marks_go_on_re_entering
title: On the paid service two preparations that one later question tells apart have, after the same free wires, the same allowed words, while both output marks go on re-entering
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reentry_on_service, same_tests: the loop, and what it takes to be alike in every word.
 2. prepare, lost, named_loss: two preparations from one cut, on both original launches.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheDrawnCellsAsTheTestAndTheGateAsTheAnswer
import Theorems.Thm_APFSEO_On_the_paid_service_that_loop_runs_for_any_number_of_rounds_with_the_task_kept_and_either_settled_end_is_then_a_paid_end_at_the_same_bill
import Theorems.Thm_APFSEO_If_two_held_distinctions_that_re_enter_and_start_opposed_can_still_be_told_after_each_of_the_two_orders_then_the_crossing_passes
import Definitions.Def_APFSEO_TheWiresIntoTheLoopRoundItAndOutOfIt
import Definitions.Def_APFSEO_ReadingAPairOfDistinctionsAfterEachOfTheTwoOrders

set_option autoImplicit false

namespace PhaseRetention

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem reentry_on_service (p : paid C hr x w s) (j : Fin 8) (hj : j = 3 ∨ j = 7) :
    let t := actW s enter
    HeldOnD gateAnswer drawn Finset.univ spin j t ∧ ¬ held (bank t.2 1) := by
  let t := actW s enter
  have a : inLoop (bank t.2 1) := by
    change inLoop (bank (actW s enter).2 1)
    rw [(entry p).2]
    exact cycle_start _
  have c := (all_prefixes (start_active p) enter).2
  refine ⟨⟨?_,?_⟩,(cycle_step _ a).2.1⟩
  · intro n i _
    have h := (all_prefixes c (repeatFull n)).2.2
    rw [run_spins] at h
    have d := (Bool.and_eq_true _ _).mp h
    fin_cases i
    · exact d.1
    · exact d.2
  · have e : (fun n => gateAnswer j (spin^[n] t)) =
        (fun n => (refresh^[n] (bank t.2 1)).2 j) := by
      funext n
      exact congrArg (fun q : St => q.2 j) (track_spins c n).2
    exact e.symm ▸ crossing_outputs _ a j hj

theorem same_tests (u v : Mem) (a : lit u = true) (b : lit v = true)
    (e : bank u 0 = bank v 0) (d : bank u 1 = bank v 1) :
    APFMark.Words.InClass G u = APFMark.Words.InClass G v := by
  apply (APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell G _ _).mpr
  constructor
  · intro i
    have h := (Bool.and_eq_true _ _).mp a
    have k := (Bool.and_eq_true _ _).mp b
    fin_cases i
    · exact h.1.trans k.1.symm
    · exact h.2.trans k.2.symm
  · intro j
    fin_cases j
    · exact congrArg Prod.fst e
    · exact congrFun (congrArg Prod.snd e) 0
    · exact congrFun (congrArg Prod.snd e) 1
    · exact congrFun (congrArg Prod.snd e) 2
    · exact congrFun (congrArg Prod.snd e) 3
    · exact congrFun (congrArg Prod.snd e) 4
    · exact congrFun (congrArg Prod.snd e) 5
    · exact congrFun (congrArg Prod.snd e) 6
    · exact congrFun (congrArg Prod.snd e) 7
    · exact congrArg Prod.fst d
    · exact congrFun (congrArg Prod.snd d) 0
    · exact congrFun (congrArg Prod.snd d) 1
    · exact congrFun (congrArg Prod.snd d) 2
    · exact congrFun (congrArg Prod.snd d) 3
    · exact congrFun (congrArg Prod.snd d) 4
    · exact congrFun (congrArg Prod.snd d) 5
    · exact congrFun (congrArg Prod.snd d) 6
    · exact congrFun (congrArg Prod.snd d) 7

theorem prepare (p : paid C hr x w s) :
    let t := actW s pairWord
    Executes step (appendW pairWord) s t ∧ charge (appendW pairWord) = ∅ ∧
    paid C hr x (w.append (appendW pairWord)) t ∧ bank t.2 0 = bank s.2 0 ∧
    bank t.2 1 = twin (bank s.2 1) := by
  obtain ⟨r,a⟩ := all_prefixes (start_active p) pairWord
  have u : bank (actW s pairWord).2 0 = bank s.2 0 :=
    bank_list (start_active p) 1 0 [true,false,false,false,false,true,false,false,false,false]
  have v : bank (actW s pairWord).2 1 = knock (knock (bank s.2 1)) :=
    bank_list (start_active p) 1 1 [true,false,false,false,false,true,false,false,false,false]
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  refine ⟨r,suffix_empty _,(paid_iff a).mpr ?_,u,v.trans (opposite _ h).1.symm⟩
  rw [u,v]
  have h' := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h).1
  exact ⟨p.2.2.1.2.2 0,(a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h').1⟩

theorem lost (p : paid C hr x w s) :
    let t := actW s pairWord
    profile s ≠ profile t ∧
    (∀ n, profile (actW s (stay n)) = profile (actW t (stay n))) ∧
    (∀ n b, profile (actW s (leave n b)) = profile (actW t (leave n b))) := by
  obtain ⟨_,_,q,u,v⟩ := prepare p
  have eq : (bank (actW s pairWord).2 1).1 = (bank s.2 1).1 :=
    (congrArg Prod.fst v).trans rfl
  refine ⟨?_,?_,?_⟩
  · intro e
    have h := ((APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell G _ _).mp e).2 13
    have d : (bank (actW s pairWord).2 1).2 3 = (bank s.2 1).2 3 := h.symm
    rw [v] at d
    exact (opposite _ (show held (bank s.2 1) from p.2.2.1.2.2 1)).2.2 d
  · intro n
    apply same_tests _ _ (service_cycle p n).2.2.1.2 (service_cycle q n).2.2.1.2
    · exact (after_entry p n).1.trans ((after_entry q n).1.trans u).symm
    · rw [(after_entry p n).2,(after_entry q n).2,eq]
  · intro n b
    obtain ⟨_,_,ps,i,j⟩ := both_exits p n b
    obtain ⟨_,_,pt,k,m⟩ := both_exits q n b
    apply same_tests _ _ (paid_lit ps) (paid_lit pt) (i.trans (k.trans u).symm)
    rw [j,m,eq]

theorem named_loss (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let s := afterService89 named83
    let t := actW s pairWord
    profile s ≠ profile t ∧
    (∀ n, profile (actW s (stay n)) = profile (actW t (stay n))) ∧
    (∀ n u, profile (actW s (leave n u)) = profile (actW t (leave n u))) :=
  lost (ServedStudy.named_start C hc b)

end PhaseRetention
