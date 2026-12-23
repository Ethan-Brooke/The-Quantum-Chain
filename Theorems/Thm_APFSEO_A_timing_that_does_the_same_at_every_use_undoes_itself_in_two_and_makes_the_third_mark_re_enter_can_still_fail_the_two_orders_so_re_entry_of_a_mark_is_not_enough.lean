/-
name: APFSEO_A_timing_that_does_the_same_at_every_use_undoes_itself_in_two_and_makes_the_third_mark_re_enter_can_still_fail_the_two_orders_so_re_entry_of_a_mark_is_not_enough
title: A timing that does the same at every use, undoes itself in two and makes the third mark re-enter can still fail the two orders, so re-entry of a mark is not enough
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fixed_result, fixed_reentry, fixed_fails: the timing on a ring.
 2. execute_program, fixed_paid, delay_loss: on the paid service, where one other order of the same gates brings two starts together.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoCrossingsTwoChangesApartAndThenFiveRounds
import Theorems.Thm_APFSEO_On_the_paid_service_two_preparations_that_one_later_question_tells_apart_have_after_the_same_free_wires_the_same_allowed_words_while_both_output_marks_go_on_re_entering
import Definitions.Def_APFSEO_TheDrawnCellsAsTheTestAndTheGateAsTheAnswer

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

theorem fixed_result (z : St) (a : held z) :
    fixedReturn z = twin z ∧ held (fixedReturn z) ∧ fixedReturn (fixedReturn z) = z ∧
    (fixedReturn z).2 3 = !z.2 3 ∧ uptake (pulse 2 z) ∧
    applyList (probe (!z.1)) (again z 2) =
      applyList (probe (!z.1)) (again (twin z) 2) := by
  rcases four z a with rfl|rfl|rfl|rfl <;> decide +kernel

theorem fixed_reentry (z : St) (a : held z) :
    ReEnters (fun k => (fixedReturn^[k] z).2 3) := by
  intro n
  have live (i : ℕ) : held (fixedReturn^[i] z) := by
    induction i with
    | zero => exact a
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fixed_result _ ih).2.1
  change (fixedReturn^[n+1] z).2 3 = value (Form.cross (normal ((fixedReturn^[n] z).2 3)))
  rw [Function.iterate_succ_apply',(fixed_result _ (live n)).2.2.2.1]
  cases (fixedReturn^[n] z).2 3 <;> rfl

theorem fixed_fails (z : St) (a : held z) : ¬ permits (pulse 2 z) := by
  intro h
  have d : passes (again z 2) := h.2
  have t := (flight_probes z a 2 (by decide)).mp d
  omega

theorem execute_program (p : paid C hr x w s) (l : List (Fin 8 → Bool)) :
    let u := program l
    let t := actW s u
    Executes step (appendW u) s t ∧ charge (appendW u) = ∅ ∧
    Active C hr x (w.append (appendW u)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = applyList l (again (bank s.2 1) 2) := by
  obtain ⟨r,a⟩ := all_prefixes (start_active p) (program l)
  obtain ⟨e,f⟩ := at_cross p 2 (by decide)
  obtain ⟨g,j⟩ := actual_masks (all_prefixes (start_active p) (crossAt 2)).2 l
  refine ⟨r,suffix_empty _,a,?_⟩
  rw [program,act_append]
  exact ⟨g.trans e,j.trans (congrArg (applyList l) f)⟩

theorem fixed_paid (p : paid C hr x w s) :
    let l := program (List.replicate 5 full)
    let t := actW s l
    paid C hr x (w.append (appendW l)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = twin (bank s.2 1) := by
  obtain ⟨_,_,a,e,f⟩ := execute_program p (List.replicate 5 full)
  have h := fixed_result (bank s.2 1) (p.2.2.1.2.2 1)
  refine ⟨(paid_iff a).mpr ?_,e,f.trans h.1⟩
  rw [e,f]
  exact ⟨p.2.2.1.2.2 0,h.2.1⟩

/-- A single paired crossing rule is reversible on settled readings,
    including the original paid realization. With the identical prefix,
    one allowed change in refresh order merges the two mark profiles. -/
theorem delay_loss (p : paid C hr x w s) :
    let t := actW s pairWord
    let l := program (probe (!(bank s.2 1).1))
    profile s ≠ profile t ∧ profile (actW s l) = profile (actW t l) := by
  obtain ⟨_,_,q,g,j⟩ := prepare p
  obtain ⟨_,_,a,e,f⟩ := execute_program p (probe (!(bank s.2 1).1))
  obtain ⟨_,_,b,m,n⟩ := execute_program q (probe (!(bank s.2 1).1))
  refine ⟨(lost p).1,same_tests _ _ a.2 b.2 (e.trans (m.trans g).symm) ?_⟩
  rw [f,n,j]
  exact (fixed_result (bank s.2 1) (p.2.2.1.2.2 1)).2.2.2.2.2

end PhaseRetention
