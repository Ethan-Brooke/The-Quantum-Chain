/-
name: APFSEO_Two_rings_that_start_alike_and_keep_to_one_change_of_each_other_always_settle_and_always_alike_after_a_number_of_changes_fixed_by_the_start
title: Two rings that start alike and keep to one change of each other always settle, and always alike, after a number of changes fixed by the start
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. opposite, add_pair, extend, launch_complete: every such beginning can be finished.
 2. terminal_phase, prefix_bound: where and when.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARunThatKeepsToOneChangeAndFinishes
import Theorems.Thm_APFSEO_Two_rings_that_start_alike_and_keep_to_one_change_of_each_other_go_through_one_list_of_stages_whichever_ring_and_whichever_open_gate_goes_first
import Theorems.Thm_APFSEO_If_neither_of_two_rings_may_be_more_than_one_gate_change_ahead_of_the_other_then_the_changes_come_in_pairs_one_on_each_ring
import Definitions.Def_APFSEO_TheStagesOfTwoRingsThatStartedAlike
import Definitions.Def_APFSEO_HowFarOneRingMayBeAheadOfTheOther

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

theorem opposite (b d : Fin 2) : b ≠ d ↔ d = other b := by
  fin_cases b <;> fin_cases d <;> decide

theorem add_pair {f : Bool} {n : ℕ} {u : Rings} {b : Fin 2} {i j : Fin 8} {l : List Click}
    (a : moves u (hit b i) = true)
    (d : moves (advance u (hit b i)) (hit (other b) j) = true)
    (h : closes f n (advance (advance u (hit b i)) (hit (other b) j)) l) :
    closes f (n+1) u (hit b i :: hit (other b) j :: l) := by
  refine ⟨(legal_pair _ _ _ _).mpr ⟨rfl,rfl,(opposite b _).mpr rfl,a,d,h.1⟩,?_,h.2.2⟩
  simp only [List.length_cons,h.2.1]
  omega

/-- Every finite prefix that obeys the one-change lead can be completed
    with the same bound. All maximal such prefixes have the same length. -/
theorem extend {f : Bool} {n : ℕ} {u : Rings} {l : List Click} (a : layer f n u)
    (b : n ≤ capRows f) (e : legal u l) : ∃ r, closes f n u (l ++ r) := by
  induction n generalizing u l with
  | zero =>
    obtain ⟨g,h⟩ := finish a
    cases l with
    | nil => exact ⟨[],e,rfl,g⟩
    | cons c l =>
      have v := ((Bool.and_eq_true _ _).mp e.1).1
      rw [SerialContact.blocked h c] at v
      contradiction
  | succ n ih =>
    have p := complete a b
    have m : n ≤ capRows f := by omega
    have afterFirst (side : Fin 2) (i : Fin 8) (q : moves u (hit side i) = true) :
        ∃ r, closes f (n+1) u (hit side i :: r) := by
      obtain ⟨⟨j,d⟩,t⟩ := (p side).2 i q
      obtain ⟨r,h⟩ := ih (t j d) m (l := []) ⟨rfl,rfl,lead_nil 1⟩
      exact ⟨hit (other side) j :: r,add_pair q d h⟩
    match l with
    | [] =>
      obtain ⟨i,q⟩ := (p 0).1
      obtain ⟨r,t⟩ := afterFirst 0 i q
      exact ⟨hit 0 i :: r,t⟩
    | [c] =>
      obtain ⟨side,i,skip⟩ := c
      have r : skip = false := (no_contact_gap e.2.1).1
      subst skip
      exact afterFirst side i ((Bool.and_eq_true _ _).mp e.1).1
    | c :: d :: l =>
      obtain ⟨side,i,skip⟩ := c
      obtain ⟨bank,j,late⟩ := d
      obtain ⟨t,v,k,h,w,q⟩ := (legal_pair _ _ _ _).mp e
      change skip = false at t
      change late = false at v
      have eq : bank = other side := (opposite side bank).mp k
      subst skip late bank
      obtain ⟨r,y⟩ := ih (((p side).2 i h).2 j w) m q
      exact ⟨r,add_pair h w y⟩

theorem launch_complete {a : St} (ha : held a) {l : List Click}
    (e : legal (fire (a,a)) l) :
    ∃ r, closes (branchOf a) (roundsLeft a) (fire (a,a)) (l ++ r) :=
  extend (launch a ha).1 (launch a ha).2 e

theorem terminal_phase {a : St} (ha : held a) {l : List Click}
    (e : legal (fire (a,a)) l) (q : jointRest (run (fire (a,a)) l)) :
    l.length = 2*roundsLeft a ∧ run (fire (a,a)) l =
      (lastPhase (branchOf a),lastPhase (branchOf a)) := by
  obtain ⟨r,t⟩ := launch_complete ha e
  have u := terminal t.1.1 q
  subst r
  simpa using t.2

theorem prefix_bound {a : St} (ha : held a) {l : List Click}
    (e : legal (fire (a,a)) l) : l.length ≤ 2*roundsLeft a ∧
    (l.length = 2*roundsLeft a ↔ jointRest (run (fire (a,a)) l)) := by
  obtain ⟨r,t⟩ := launch_complete ha e
  have m := t.2.1
  rw [List.length_append] at m
  refine ⟨by omega,⟨?_,fun h => (terminal_phase ha e h).1⟩⟩
  intro g
  have r0 : r = [] := List.length_eq_zero_iff.mp (by omega)
  subst r
  have endEq := t.2.2
  rw [List.append_nil] at endEq
  rw [endEq]
  cases h : branchOf a <;> unfold jointRest <;> decide

end SharedOrigin
