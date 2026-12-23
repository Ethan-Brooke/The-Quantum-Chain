/-
name: APFSEO_On_the_paid_service_rings_prepared_alike_settle_alike_if_they_keep_to_one_change_may_run_on_if_two_are_allowed_and_may_come_apart_if_four_are_each_for_three_units
title: On the paid service rings prepared alike settle alike if they keep to one change, may run on if two are allowed, and may come apart if four are, each for three units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. with_probe, held_result, from_prefix: one change.
 2. duration, lost: two and four.
 3. common_start: all three from one preparation, on both original launches.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARunOnTheServiceLeavesAndWhatItCosts
import Theorems.Thm_APFSEO_If_one_ring_may_be_two_changes_ahead_two_rings_that_started_alike_can_run_on_for_ever_and_if_four_they_can_settle_a_quarter_turn_apart
import Theorems.Thm_APFSEO_Two_rings_that_started_alike_settle_alike_exactly_when_their_numbers_of_changes_agree_in_sixteens_and_the_end_alone_does_not_tell_the_start_but_the_end_with_the_number_does
import Definitions.Def_APFSEO_RunsWithABoundOnTheLeadAndFourThatLeadToOneCommonState
import Definitions.Def_APFSEO_TheCommonEndOfTwoRingsByTheirCommonStart

set_option autoImplicit false

namespace SharedOrigin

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

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

open SerialContact (trial settled)

open ContactStudy (sees17 test17 reading17)

theorem with_probe (p : paid C hr x w s) {l : List Click} {y z : St}
    (hy : held y) (hz : held z) (e : run (fire (rings s)) l = (y,z)) :
    receipt C hr x w s l y z := by
  obtain ⟨a,b,c,d,_⟩ := settled p l hy hz e
  obtain ⟨q,_,v⟩ := reading17 a
  have f : bank (trial w s l).2.2 1 = z := congrArg Prod.snd b
  rw [f] at q
  exact ⟨a,b,c,d,q,v⟩

theorem held_result (a : St) : held (result a) := by
  unfold result
  cases branchOf a <;> decide

theorem from_prefix {a : St} (ha : held a) (p : paid C hr x w s)
    (e : rings s = (a,a)) (l : List Click) (v : legal (fire (a,a)) l) :
    ∃ r, closes (branchOf a) (roundsLeft a) (fire (a,a)) (l ++ r) ∧
      receipt C hr x w s (l ++ r) (result a) (result a) := by
  obtain ⟨r,t⟩ := launch_complete ha v
  exact ⟨r,t,with_probe p (held_result a) (held_result a) (by rw [e]; exact t.2.2)⟩

theorem duration {a : St} (ha : held a) (p : paid C hr x w s)
    (e : rings s = (a,a)) (n : ℕ) :
    ∃ l, block (fire (a,a)) SerialContact.hub 2 l ∧ closedCount l ∧
      32*n ≤ l.length ∧ (∀ i, ¬jointRest (run (fire (a,a)) (l.take i))) ∧
      block (fire (a,a)) (z3,z3) 2 (l ++ SerialContact.we33) ∧
      receipt C hr x w s (l ++ SerialContact.we33) z3 z3 := by
  obtain ⟨l,g,q,t,d,j⟩ := long_prefix a ha n
  exact ⟨l,g,q,t,d,j,with_probe p (by decide) (by decide) (by rw [e]; exact j.2.2.2)⟩

theorem lost {a : St} (ha : held a) (p : paid C hr x w s)
    (e : rings s = (a,a)) :
    ∃ l, block (fire (a,a)) (z0,z3) 4 l ∧ countA l = countB l + 4 ∧
      receipt C hr x w s l z0 z3 := by
  obtain ⟨l,t,d⟩ := split_from_any a ha
  exact ⟨l,t,d,with_probe p (by decide) (by decide) (by rw [e];exact t.2.2.2)⟩

/-- The same actual preparation can support all three comparisons.
    There is no requirement to execute different suffixes on one trial. -/
theorem common_start (C : NNReal) (hc : 1 ≤ C) (d : Bool) (a : St) (ha : held a) :
    let y := start site d named83
    ∃ k : List Lead,
      let w := serveThenSettle89.append (appendW k)
      let s := actW (afterService89 named83) k
      paid C (respects hc) y w s ∧ rings s = (a,a) ∧
      (∃ l, closes (branchOf a) (roundsLeft a) (fire (a,a)) l ∧
        receipt C (respects hc) y w s l (result a) (result a)) ∧
      (∀ n : ℕ, ∃ l, block (fire (a,a)) (z3,z3) 2 l ∧ 32*n ≤ l.length ∧
        receipt C (respects hc) y w s l z3 z3) ∧
      (∃ l, block (fire (a,a)) (z0,z3) 4 l ∧ countA l = countB l + 4 ∧
        receipt C (respects hc) y w s l z0 z3) := by
  obtain ⟨k,p,e⟩ := ContactStudy.prepare (named_start C hc d) a a ha ha
  refine ⟨k,p,e,?_,?_,lost ha p e⟩
  · obtain ⟨r,h,q⟩ := from_prefix ha p e [] ⟨rfl,rfl,lead_nil 1⟩
    exact ⟨r,h,q⟩
  · intro n
    obtain ⟨l,_,_,t,_,g,b⟩ := duration ha p e n
    exact ⟨_,g,by rw [List.length_append];omega,b⟩

end SharedOrigin
