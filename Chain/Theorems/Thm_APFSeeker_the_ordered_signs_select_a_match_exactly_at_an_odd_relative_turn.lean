/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_ordered_signs_select_a_match_exactly_at_an_odd_relative_turn
title: The real heading assignment matches precisely when the second ordered pair is a quarter ahead or behind
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The real heading assignment matches precisely when the second ordered pair is a quarter ahead or behind. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_turn_permits_both_relative_signs_but_one_identical_placement_has_equal_cross_terms
import Theorems.Thm_APFSeeker_reflection_already_pairs_the_incoming_fields_before_the_focusing_lap

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

/-- Pure pre-write criterion. No occurrence of the writer or its carrier. -/
theorem oddTurn (x y : D) :
    (opposed (pairOf (row x) (row y)) ∧ alive (pairOf (row x) (row y))) ↔
    y = J x ∨ y = rev (J x) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [opposed,alive,pairOf,row,TwoWays.cmul,signZ,J,rev]

theorem signs (x y : D) :
    (y = J x ∨ y = rev (J x)) ↔ (x.1 = x.2 ↔ y.1 ≠ y.2) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem oneOrBoth (x y : D) :
    (opposed (pairOf (row x) (row (J y))) ↔ ¬opposed (pairOf (row x) (row y))) ∧
    (opposed (pairOf (row (J x)) (row (J y))) ↔ opposed (pairOf (row x) (row y))) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [opposed,pairOf,row,TwoWays.cmul,signZ,J]

theorem exactPhase (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : D) :
    reaches C hr (CornerScalar.state (8,0) (initial (pairOf (row x) (row y)))) ↔
    y = J x ∨ y = rev (J x) :=
  (scaled C hc hr _).trans (oddTurn x y)

theorem twoAssignments (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : D) (b : Bool) :
    oriented (spread false) ∧ oriented (spread b) ∧
    (reaches C hr (CornerScalar.state (8,0)
      (initial (pairOf (spread false x) (spread b (J x))))) ↔ b = true) := by
  refine ⟨bothOriented _,bothOriented _,?_⟩
  rw [scaled C hc hr,(signedPair b x).2]
  obtain ⟨a,c⟩ := x
  cases b <;> cases a <;> cases c <;>
    simp [opposed,alive,CornerScalar.joint,CornerScalar.num,factors,pairOf,TwoWays.cmul,signZ]

end Seeker.Raw243
