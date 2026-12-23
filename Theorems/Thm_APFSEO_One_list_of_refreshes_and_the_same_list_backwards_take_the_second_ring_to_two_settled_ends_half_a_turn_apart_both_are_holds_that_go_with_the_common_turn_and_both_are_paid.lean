/-
name: APFSEO_One_list_of_refreshes_and_the_same_list_backwards_take_the_second_ring_to_two_settled_ends_half_a_turn_apart_both_are_holds_that_go_with_the_common_turn_and_both_are_paid
title: One list of refreshes and the same list backwards take the second ring to two settled ends half a turn apart, both are holds that go with the common turn, and both are paid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. equal_requests, unbiased: every gate is tried as often, and each choice is its own mirror.
 2. first_change, opposite_results: from every settled start.
 3. inverses, common, either_direction: as a quarter turn on or back.
 4. paid_directions, distinguish: on the service, and told apart by one question.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AListOfSevenRefreshesReadForwardOrBackward
import Theorems.Thm_APFSEO_If_each_crossing_wakes_the_ring_and_one_fixed_order_keeps_opposite_starts_apart_the_ring_settles_to_its_count_of_knocks_and_on_the_service_this_is_seen_in_what_may_follow
import Definitions.Def_APFSEO_HistoriesInWhichOneFixedOrderKeepsOppositeStartsApartAtEachCrossing

set_option autoImplicit false

namespace OneStep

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open APFSib.MobiusOccupant.ContextHoldReach (mono cknock)

theorem equal_requests :
    requests false = (requests true).reverse ∧
    ∀ b i, ((requests b).filter (fun m => m i)).length = 6 := by
  exact ⟨rfl,by decide⟩

theorem unbiased : ∀ b, (requests b).map swapG = requests b := by
  have a : swapG driveMask = driveMask := by decide
  have d : swapG restMask = restMask := by decide
  have e : swapG full = full := by decide
  intro b
  cases b <;> simp [requests,a,d,e]

theorem inverses (o : RawRotation.PairState) :
    RingExperiment.turn.act (back.act o) = o ∧ back.act (RingExperiment.turn.act o) = o := by
  constructor <;> funext ⟨i,j⟩ <;> fin_cases i <;> cases j <;>
    simp [RingExperiment.turn,back,Hold.act,mono]

theorem common (o : RawRotation.PairState) (b : Bool) :
    (signedStep b).act (cknock o) = cknock ((signedStep b).act o) := by
  funext ⟨i,j⟩
  cases b <;> fin_cases i <;> cases j <;>
    simp [signedStep,RingExperiment.turn,back,Hold.act,mono,cknock]

theorem first_change (z : St) (h : held z) :
    uptake (pulse 1 z) ∧ update driveMask (again z 1) = z ∧
    update restMask (again z 1) = again z 2 := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> decide

theorem opposite_results (z : St) (h : held z) (b : Bool) :
    applyList (requests b) (again z 1) = exitPhase z b ∧ held (exitPhase z b) := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- Compare with the earlier response frozen at completion. No assertion
    that an unsettled cut is itself a held input. -/
theorem either_direction (r z : St) (h : held z) (b : Bool) :
    (signedStep b).act (pair r (knock z)) = pair r (exitPhase z b) := by
  cases b
  · change back.act (pair r (knock z)) = pair r z
    rw [← turn_one r z h]
    exact (inverses _).2
  · change RingExperiment.turn.act (pair r (knock z)) = pair r (twin z)
    have k := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z h).1
    rw [turn_one _ _ k,(PhaseRetention.opposite _ h).1]

theorem paid_directions (p : paid C hr x w s) (b : Bool) :
    let z := bank s.2 1
    let l := routed b
    let t := actW s l
    let j := w.append (appendW l)
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧ paid C hr x j t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = exitPhase z b ∧
    raw t.2 = (signedStep b).act (pair (bank s.2 0) (knock z)) ∧
    charge (j.append Blank362.screen) = keys ∧
    ∀ ε, bill86 ε (j.append Blank362.screen) = 3*ε := by
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  obtain ⟨a,q⟩ := opposite_results _ h b
  obtain ⟨run,l⟩ := all_prefixes (start_active p) (routed b)
  obtain ⟨e,f⟩ := at_cross p 1 (by decide)
  obtain ⟨g,i⟩ := actual_masks (all_prefixes (start_active p) (crossAt 1)).2 (requests b)
  have k : bank (actW s (routed b)).2 0 = bank s.2 0 ∧
      bank (actW s (routed b)).2 1 = exitPhase (bank s.2 1) b := by
    rw [routed,act_append]
    exact ⟨g.trans e,i.trans ((congrArg (applyList (requests b)) f).trans a)⟩
  have done := (paid_iff l).mpr (by rw [k.1,k.2];exact ⟨p.2.2.1.2.2 0,q⟩)
  refine ⟨run,suffix_empty _,done,k.1,k.2,?_,(Blank362.reading done).2⟩
  rw [← pair_reads,k.1,k.2,either_direction _ _ h]

/-- The same positive question separates the two paid returns. -/
theorem distinguish (p : paid C hr x w s) :
    let v := w.append (appendW (routed false))
    let j := w.append (appendW (routed true))
    ¬ (answer C x v ↔ answer C x j) ∧ ¬ sameFutures C x v j := by
  intro v j
  obtain ⟨_,_,a,_,u,_⟩ := paid_directions p false
  obtain ⟨_,_,b,_,t,_⟩ := paid_directions p true
  have d : ¬ (answer C x v ↔ answer C x j) := by
    intro e
    have q := (Blank362.reading a).1.symm.trans (e.trans (Blank362.reading b).1)
    rw [u,t] at q
    have l : ∀ i j : Bool, (i = true ↔ j = true) → i = j := by decide
    exact (PhaseRetention.opposite (bank s.2 1) (p.2.2.1.2.2 1)).2.2 (l _ _ q).symm
  exact ⟨d,fun e => d (e Blank362.screen)⟩

end OneStep
