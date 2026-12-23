/-
name: APFSEO_On_the_paid_service_two_runs_that_share_their_first_six_changes_settle_in_different_ends_by_which_ring_made_the_seventh_and_other_runs_never_settle_however_long_they_are
title: On the paid service two runs that share their first six changes settle in different ends, by which ring made the seventh, and other runs never settle however long they are
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. realization, service_range: what is reached on the service is what the runs reach.
 2. two_orders, separation, original: the two runs, on both original launches.
 3. period, more_time: a loop of thirty two changes that never settles both.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatIsReachedOnTheServiceByARunAndTwoRunsWithOneBeginning
import Theorems.Thm_APFSEO_Where_two_rings_settle_is_fixed_by_their_starts_and_by_how_many_gate_changes_each_has_made_whatever_the_order_and_whatever_contacts_were_missed
import Theorems.Thm_APFSEO_Every_such_run_is_done_on_the_paid_service_by_free_wires_one_for_each_gate_change_and_one_for_the_contact_with_the_task_kept_at_each_cut
import Theorems.Thm_APFSEO_From_every_pair_of_settled_starts_twelve_of_the_sixteen_pairs_of_settled_ends_are_reached_with_no_contact_missed_and_the_other_four_with_one_missed
import Definitions.Def_APFSEO_TheChangesMadeOnEachOfTheTwoRings
import Definitions.Def_APFSEO_ARunOfSingleGateChangesAsARunOfWires

set_option autoImplicit false

namespace SerialContact

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open ContactStudy (rings)

theorem realization (p : paid C hr x w s) (y z : St) (hy : held y) (hz : held z) (n : ℕ) :
    realized C hr x w s y z n ↔ path (fire (rings s)) (y,z) n := by
  constructor
  · rintro ⟨l,a,c,_,r,_⟩
    exact ⟨l,a,c,(throughout p l).2.symm.trans r⟩
  · rintro ⟨l,a,c,r⟩
    exact ⟨l,a,c,settled p l hy hz r⟩

theorem service_range (p : paid C hr x w s) (y z : St) (hy : held y) (hz : held z) :
    (realized C hr x w s y z 0 ↔ ¬ forbidden y z) ∧
    realized C hr x w s y z (if forbidden y z then 1 else 0) := by
  have a : held (rings s).1 := p.2.2.1.2.2 0
  have b : held (rings s).2 := p.2.2.1.2.2 1
  exact ⟨(realization p y z hy hz 0).trans (twelve _ _ _ _ a b hy hz),
    (realization p y z hy hz _).mpr (minimum _ _ _ _ a b hy hz)⟩

theorem two_orders :
    firstA.take 6 = firstB.take 6 ∧ firstA.length = 12 ∧ firstB.length = 12 ∧
    valid (fire (z1,z1)) firstA = true ∧ valid (fire (z1,z1)) firstB = true ∧
    misses firstA = 0 ∧ misses firstB = 0 ∧
    (countA firstA,countB firstA) = (8,4) ∧ (countA firstB,countB firstB) = (4,8) ∧
    run (fire (z1,z1)) firstA = (z3,z2) ∧ run (fire (z1,z1)) firstB = (z2,z3) := by
  decide +kernel

theorem separation (p : paid C hr x w s) (h : rings s = (z1,z1)) :
    let u := trial w s firstA
    let v := trial w s firstB
    paid C hr x u.1 u.2 ∧ paid C hr x v.1 v.2 ∧
    answer C x u.1 ∧ ¬answer C x v.1 ∧
    ∀ ε, bill86 ε u.1 = 3*ε ∧ bill86 ε v.1 = 3*ε ∧
      bill86 ε (u.1.append Blank362.screen) = 3*ε := by
  obtain ⟨_,_,_,_,_,_,_,_,_,f,g⟩ := two_orders
  rw [← h] at f g
  obtain ⟨a,_,_,r,t,d⟩ := settled p firstA (by decide : held z3) (by decide : held z2) f
  obtain ⟨b,_,_,q,o,_⟩ := settled p firstB (by decide : held z2) (by decide : held z3) g
  exact ⟨a,b,t.mpr rfl,fun e => Bool.false_ne_true (o.mp e),fun ε => ⟨r ε,q ε,d ε⟩⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (d : Bool) :
    let y := start site d named83
    let s₀ := afterService89 named83
    ∃ l : List Lead,
      let w := serveThenSettle89.append (appendW l)
      let s := actW s₀ l
      let u := trial w s firstA
      let v := trial w s firstB
      paid C (respects hc) y u.1 u.2 ∧ paid C (respects hc) y v.1 v.2 ∧
      answer C y u.1 ∧ ¬answer C y v.1 ∧
      ∀ ε, bill86 ε u.1 = 3*ε ∧ bill86 ε v.1 = 3*ε ∧
        bill86 ε (u.1.append Blank362.screen) = 3*ε := by
  obtain ⟨l,p,h⟩ := ContactStudy.prepare (named_start C hc d) z1 z1 (by decide) (by decide)
  exact ⟨l,separation p h⟩

theorem period :
    valid hub cycle32 = true ∧ misses cycle32 = 0 ∧ countA cycle32 = 16 ∧
    countB cycle32 = 16 ∧ run hub cycle32 = hub ∧
    (∀ i : Fin 33, ¬(held (run hub (cycle32.take i.val)).1 ∧
      held (run hub (cycle32.take i.val)).2)) := by
  decide +kernel

theorem more_time (n : ℕ) :
    ∃ l, valid hub l = true ∧ misses l = 0 ∧ l.length = 32*n ∧ run hub l = hub := by
  induction n with
  | zero => exact ⟨[],rfl,rfl,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨l,p,m,k,e⟩ := ih
    obtain ⟨a,b⟩ := append_moves hub l cycle32
    obtain ⟨v,t,_,_,g,_⟩ := period
    refine ⟨l ++ cycle32,by rw [a,p,e,v]; rfl,by rw [b,m,t],?_,?_⟩
    · rw [List.length_append,k,show cycle32.length = 32 by decide]
      omega
    · change List.foldl advance hub (l ++ cycle32) = hub
      rw [List.foldl_append]
      exact (congrArg (fun y => run y cycle32) e).trans g

end SerialContact
