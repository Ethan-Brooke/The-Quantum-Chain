/-
name: APFSEO_The_same_eight_gate_changes_on_two_rings_either_settle_both_or_leave_both_running_for_as_long_as_one_likes_by_whether_one_contact_was_missed_with_all_sixteen_gates_alike
title: The same eight gate changes on two rings either settle both or leave both running for as long as one likes, by whether one contact was missed, with all sixteen gates alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. eighth, blocked, no_joint_cut: the two cuts differ in their drives alone.
 2. long_active, delayed_read: on the service, after any delay, twelve settled ends are still open.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_BothRingsSettledAndTheEightChangesWithOneContactMissedOrNot
import Theorems.Thm_APFSEO_On_the_paid_service_two_runs_that_share_their_first_six_changes_settle_in_different_ends_by_which_ring_made_the_seventh_and_other_runs_never_settle_however_long_they_are
import Theorems.Thm_APFSEO_Where_two_rings_are_equal_no_rule_that_goes_by_the_pair_alone_and_treats_the_rings_alike_can_pick_one_of_them_to_change_and_the_only_such_change_is_both_at_once
import Definitions.Def_APFSEO_WhatIsReachedOnTheServiceByARunAndTwoRunsWithOneBeginning
import Definitions.Def_APFSEO_TwoRingsEqualAfterThreeChangesEachAndWhatCanComeNext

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

theorem blocked {u : Rings} (h : jointRest u) (c : Click) : moves u c = false := by
  have d : ∀ a : St, held a → (eightStep a.1 a.2 c.2.1 != a.2 c.2.1) = false := by
    intro a e
    simp [congrFun e c.2.1]
  by_cases k : c.1 = 0
  · simpa only [moves,if_pos k] using d _ h.1
  · simpa only [moves,if_neg k] using d _ h.2

theorem no_joint_cut {u : Rings} {l : List Click}
    (v : valid u l = true) (n : ¬jointRest (run u l)) (i : ℕ) :
    ¬jointRest (run u (l.take i)) := by
  induction l generalizing u i with
  | nil => simpa using n
  | cons c l ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp v
    cases i with
    | zero =>
      intro e
      have q := blocked (u := u) e c
      simp [q] at a
    | succ j => exact ih b n j

theorem eighth :
    (test8 true).map (fun c => (c.1,c.2.1)) = (test8 false).map (fun c => (c.1,c.2.1)) ∧
    valid (fire (z1,z1)) (test8 true) = true ∧ valid (fire (z1,z1)) (test8 false) = true ∧
    misses (test8 true) = 1 ∧ misses (test8 false) = 0 ∧
    run (fire (z1,z1)) (test8 true) = (z2,z2) ∧
    run (fire (z1,z1)) (test8 false) = hub ∧ seen hub = seen (z2,z2) ∧
    hub.1.2 = z2.2 ∧ hub.2.2 = z2.2 ∧
    hub.1.1 ≠ z2.1 ∧ hub.2.1 ≠ z2.1 := by decide +kernel

theorem long_active (n : ℕ) :
    ∃ r, valid (fire (z1,z1)) (test8 false ++ r) = true ∧ misses (test8 false ++ r) = 0 ∧
      r.length = 32*n ∧ run (fire (z1,z1)) (test8 false ++ r) = hub ∧
      ∀ i, ¬jointRest (run (fire (z1,z1)) ((test8 false ++ r).take i)) := by
  obtain ⟨r,h,k,d,e⟩ := more_time n
  obtain ⟨_,_,v,_,g,_,u,_⟩ := eighth
  obtain ⟨a,b⟩ := append_moves (fire (z1,z1)) (test8 false) r
  rw [v,u,h] at a
  rw [g,k] at b
  have j : run (fire (z1,z1)) (test8 false ++ r) = hub := by
    change List.foldl advance (fire (z1,z1)) (test8 false ++ r) = hub
    rw [List.foldl_append]
    exact (congrArg (fun y => run y r) u).trans e
  refine ⟨r,a,b,d,j,no_joint_cut a ?_⟩
  rw [j]
  unfold jointRest
  decide

/-- For any prescribed finite delay the prompt branch can still return
    held and paid, with either reading on bank B. -/
theorem delayed_read (p : paid C hr x w s) (h : rings s = (z1,z1)) (n : ℕ)
    (y z : St) (hy : held y) (hz : held z) (eligible : ¬ forbidden y z) :
    ∃ r l : List Click,
      let word := test8 false ++ r ++ l
      let t := trial w s word
      valid (fire (rings s)) word = true ∧ misses word = 0 ∧ r.length = 32*n ∧
      (∀ i, ¬jointRest (run (fire (rings s)) ((test8 false ++ r).take i))) ∧
      paid C hr x t.1 t.2 ∧ rings t.2 = (y,z) ∧
      (∀ ε, bill86 ε t.1 = 3*ε) ∧ (answer C x t.1 ↔ z.2 3 = true) := by
  obtain ⟨r,v,m,d,t,q⟩ := long_active n
  have go := depart y z hy hz
  rw [if_neg eligible] at go
  obtain ⟨l,k,j,e⟩ := go
  obtain ⟨a,b⟩ := append_moves (fire (z1,z1)) (test8 false ++ r) l
  rw [v,t,k] at a
  rw [m,j] at b
  have g : run (fire (rings s)) (test8 false ++ r ++ l) = (y,z) := by
    rw [h]
    unfold run
    rw [List.foldl_append]
    exact (congrArg (fun a => run a l) t).trans e
  obtain ⟨u,o,_,price,ans,_⟩ := settled p _ hy hz g
  exact ⟨r,l,by rw [h];exact a,b,d,by rw [h];exact q,u,o,price,ans⟩

end SerialContact
