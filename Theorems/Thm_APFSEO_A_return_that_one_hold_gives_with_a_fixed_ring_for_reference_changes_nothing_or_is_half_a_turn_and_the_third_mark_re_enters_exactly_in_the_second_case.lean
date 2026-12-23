/-
name: APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case
title: A return that one hold gives with a fixed ring for reference changes nothing or is half a turn, and the third mark re-enters exactly in the second case
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. all_common, same_bank, commutes, orbit: what such a hold must do.
 2. alternatives, both_possible: the two cases.
 3. output_test: a mark that re-enters at each pair of crossings.
note: So the common turn and the hold do not say which way. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart
import Theorems.Thm_APFSEO_Both_starts_can_be_prepared_from_one_paid_cut_and_after_two_changes_a_return_can_undo_itself_though_neither_of_the_two_mirror_orders_does
import Theorems.Thm_APFSEO_One_list_of_refreshes_and_the_same_list_backwards_take_the_second_ring_to_two_settled_ends_half_a_turn_apart_both_are_holds_that_go_with_the_common_turn_and_both_are_paid
import Definitions.Def_APFSEO_AListOfSevenRefreshesReadForwardOrBackward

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

theorem all_common (h : Hold 2) (o : PairState) :
    h.act (cknock o) = cknock (h.act o) := by
  funext ⟨i,j⟩
  cases p : h.b i <;> cases q : h.c i <;> cases j <;> simp [Hold.act,mono,cknock,p,q]

/-- The two opposite inputs alone exclude a swap with the reference. -/
theorem same_bank {r : St} {F : St → St} {g : Hold 2}
    (e : ∀ z, held z → g.act (pair r (knock z)) = pair r (F z)) :
    g.σ 1 = 1 := by
  have ne : g.σ 0 ≠ 1 := by
    intro bad
    have a : g.act (pair r (knock z0)) (0,false) = r.2 3 :=
      congrFun (e z0 (by decide)) (0,false)
    have b : g.act (pair r (knock z2)) (0,false) = r.2 3 :=
      congrFun (e z2 (by decide)) (0,false)
    have diff := a.trans b.symm
    cases p : g.b 0 <;> cases q : g.c 0 <;>
      simp [Hold.act,mono,pair,bad,p,q] at diff <;> revert diff <;> decide
  have k : g.σ 0 = 0 := (show ∀ i : Fin 2, i ≠ 1 → i = 0 by decide) _ ne
  apply (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide)
  intro bad
  exact (show (1 : Fin 2) ≠ 0 by decide) (g.σ.injective (bad.trans k.symm))

theorem commutes {r : St} {F : St → St} (h : uniformReturn r F) (z : St) (hz : held z) :
    F (knock z) = knock (F z) := by
  obtain ⟨hr,hf,g,realize⟩ := h
  have hz' := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  have same := same_bank realize
  have eq : g.act (pair (knock r) (knock (knock z))) = pair (knock r) (knock (F z)) := by
    rw [pair_knock r (knock z) hr hz',pair_knock r (F z) hr (hf z hz).1]
    change g.act (cknock (pair r (knock z))) = cknock (pair r (F z))
    rw [all_common,realize z hz]
  apply Blank362.determine (hf _ hz').1
    (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (hf z hz).1).1
  · rw [(hf _ hz').2]
    change (!z.1) = !(F z).1
    rw [(hf z hz).2]
  · calc
      (F (knock z)).2 3 = g.act (pair r (knock (knock z))) (1,false) :=
        congrFun (realize _ hz').symm (1,false)
      _ = g.act (pair (knock r) (knock (knock z))) (1,false) := by
        simp [Hold.act,mono,pair,same]
      _ = (knock (F z)).2 3 := congrFun eq (1,false)

theorem orbit (z : St) (h : held z) : ∃ k : ℕ, z = knock^[k] z0 := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨3,by decide⟩

theorem alternatives {r : St} {F : St → St} (h : uniformReturn r F) :
    (∀ z, held z → F z = z) ∨ (∀ z, held z → F z = twin z) := by
  have a : held z0 := by decide
  have e (k : ℕ) : F (knock^[k] z0) = knock^[k] (F z0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',commutes h _ (held_count z0 a k),ih,
        Function.iterate_succ_apply']
  rcases two_states (F z0) z0 (h.2.1 z0 a).1 a (h.2.1 z0 a).2 with v|v
  · left
    intro z hz
    obtain ⟨k,rfl⟩ := orbit z hz
    rw [e,v]
  · right
    intro z hz
    obtain ⟨k,rfl⟩ := orbit z hz
    rw [e,v,twin_count _ a]

theorem both_possible (r : St) (hr : held r) (b : Bool) : uniformReturn r (fun z => exitPhase z b) := by
  refine ⟨hr,?_,?_⟩
  · intro z hz
    exact ⟨(opposite_results z hz b).2,by cases b <;> rfl⟩
  · exact ⟨signedStep b,fun z hz => either_direction r z hz b⟩

/-- One independent output duty, sampled once per pair of crossings.
    This is not re-entry of the drive at each crossing. -/
theorem output_test {r : St} {F : St → St} (h : uniformReturn r F) :
    (∃ z, held z ∧ ReEnters (fun k => (F^[k] z).2 3)) ↔
    (∀ z, held z → F z = twin z) := by
  constructor
  · rintro ⟨z,hz,re⟩
    rcases alternatives h with v|v
    · have bad : (F z).2 3 = !z.2 3 := bit_step re 0
      rw [v _ hz] at bad
      exact absurd bad ((show ∀ b : Bool, b ≠ !b by decide) _)
    · exact v
  · intro v
    have a : held z0 := by decide
    refine ⟨z0,a,?_⟩
    have live (i : ℕ) : held (F^[i] z0) := by
      induction i with
      | zero => exact a
      | succ i ih => rw [Function.iterate_succ_apply']; exact (h.2.1 _ ih).1
    intro n
    change (F^[n+1] z0).2 3 = value (Form.cross (normal ((F^[n] z0).2 3)))
    rw [Function.iterate_succ_apply',v _ (live n),← (fixed_result _ (live n)).1,
      (fixed_result _ (live n)).2.2.2.1]
    cases (F^[n] z0).2 3 <;> rfl

end OneStep
