/-
name: APFSEO_On_the_paid_service_every_run_that_can_follow_an_early_second_crossing_is_run_by_free_wires_so_where_the_ring_forks_both_ends_are_paid_ends_of_one_service
title: On the paid service every run that can follow an early second crossing is run by free wires, so where the ring forks both ends are paid ends of one service
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. at_cross, path_service: the crossing and every run after it.
 2. paid_end, paid_fork: both ends, half a turn apart, at the whole bill.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheListOfWiresUpToASecondCrossingAndWhatCanBeReachedAfterIt
import Theorems.Thm_APFSEO_On_the_live_service_any_chosen_gates_of_the_second_ring_can_go_by_one_free_wire_so_every_run_of_changes_is_run_there_step_by_step_with_the_first_ring_still
import Theorems.Thm_APFSEO_After_the_one_safe_early_crossing_one_pending_change_and_a_chain_of_four_can_go_in_any_order_but_that_the_last_of_the_chain_waits_for_the_pending_one
import Definitions.Def_APFSEO_AWireThatLetsOnlyChosenGatesOfTheSecondRingGo
import Definitions.Def_APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange

set_option autoImplicit false

namespace CausalOrder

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem at_cross (p : paid C hr x w s) (k : ℕ) (hk : k ≤ 4) :
    let t := actW s (crossAt k)
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = again (bank s.2 1) k := by
  unfold crossAt
  dsimp only
  rw [bank_list (start_active p),bank_list (start_active p)]
  interval_cases k <;> exact ⟨rfl,rfl⟩

/-- Every specified path of the response after the second crossing can
    run as selected evaluations on the data ring of the paid service. -/
theorem path_service (p : paid C hr x w s) (k : ℕ) (hk : k ≤ 4) (n : ℕ) (y : Gates)
    (path : Path (again (bank s.2 1) k) n y) :
    ∃ r : ℕ → Gates, r 0 = (again (bank s.2 1) k).2 ∧ r n = y ∧
      ∀ j, j ≤ n →
        let l := crossAt k ++ actual r j
        let t := actW s l
        Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
        Active C hr x (w.append (appendW l)) t ∧
        bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = ((bank s.2 1).1,r j) := by
  obtain ⟨r,a,m,e⟩ := path
  refine ⟨r,a,e,?_⟩
  intro j hj
  have ps := start_active p
  obtain ⟨u,v⟩ := at_cross p k hk
  have run := all_prefixes ps (crossAt k ++ actual r j)
  refine ⟨run.1,suffix_empty _,run.2,?_⟩
  have h := each_move (all_prefixes ps (crossAt k)).2 (again (bank s.2 1) k).1 r
    (by rw [a];exact v) j (fun i hi => m i (by omega))
  have c : (again (bank s.2 1) k).1 = (bank s.2 1).1 := Bool.not_not _
  rw [c] at h
  simp only [actW,List.foldl_append]
  exact ⟨h.1.trans u,h.2⟩

theorem paid_end (p : paid C hr x w s) (k : ℕ) (hk : k ≤ 4) (y : Gates)
    (t : EndsAt (again (bank s.2 1) k) y) :
    Reaches C hr x w s k ((bank s.2 1).1,y) := by
  obtain ⟨q,n,h⟩ := t
  obtain ⟨r,_,e,a⟩ := path_service p k hk n y h
  obtain ⟨run,b,g,u,v⟩ := a n le_rfl
  rw [e] at v
  rw [show (again (bank s.2 1) k).1 = (bank s.2 1).1 from Bool.not_not _] at q
  refine ⟨actual r n,run,b,(paid_iff g).mpr ?_,u,v⟩
  rw [u,v]
  exact ⟨p.2.2.1.2.2 0,q⟩

theorem paid_fork (p : paid C hr x w s) (k : ℕ)
    (h : k = 1 ∨ k = 2 ∨ k = 3 ∧ (bank s.2 1).1 = false) :
    let z := bank s.2 1
    Reaches C hr x w s k z ∧ Reaches C hr x w s k (knock (knock z)) ∧ z ≠ knock (knock z) := by
  have hz : held (bank s.2 1) := p.2.2.1.2.2 1
  have hk : k ≤ 4 := by omega
  obtain ⟨a,b⟩ := all_forks _ hz k h
  have t := paid_end p _ hk _ b
  have d (z : St) (hz : held z) : z ≠ knock (knock z) := by
    rcases four z hz with rfl|rfl|rfl|rfl <;> decide
  refine ⟨paid_end p _ hk _ a,?_,d _ hz⟩
  have eq (z : St) : (z.1,(knock (knock z)).2) = knock (knock z) :=
    Prod.ext (Bool.not_not _).symm rfl
  rw [eq] at t
  exact t

end CausalOrder
