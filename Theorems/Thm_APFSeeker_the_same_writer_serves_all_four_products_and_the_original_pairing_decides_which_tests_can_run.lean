/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_same_writer_serves_all_four_products_and_the_original_pairing_decides_which_tests_can_run
title: All four products are served and the matching of the two source factors determines the open directions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: All four products are served and the matching of the two source factors determines the open directions. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_home_writer_passes_both_opposed_entries_with_the_same_gain_for_every_localized_input
import Definitions.Def_APFSeeker_TheFourProductStartsAndTheFullWordOfTheTwoDirectionTest
import Theorems.Thm_APFSeeker_the_original_family_and_every_spent_prefix_survive_the_two_directions_experiment

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem originalFactor (i : Bool) : cross i i = start i := by cases i <;> rfl

theorem capacity (C : NNReal) (hc : 1 ≤ C) : 3 ≤ cap C gTwo := by
  rw [← basic]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem runProducts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    let x := cross i j
    WriterBoundary.ServesAt C hr (Match128.six x)
      (act (TurnWriter.writer site) (Match128.six x)) ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 := by
  intro x
  have openPair : TwoWaysGrid.gainPair false ((Match128.six x).1.2 site site) ≠ zeroJ := by
    change Home100.twoFlightReading (onlyAtJ site site (factors i j)) ≠ zeroJ
    rw [homeMap]
    cases i <;> cases j <;> decide +kernel
  have srv := (FullLinkedService.service_iff C hc hr (Match128.six x)).mpr openPair
  have ex : Executes step Coupling.trial x (ready x) :=
    (executes_append step Coupling.motion (TurnWriter.writeServe site) _ _).mpr
      ⟨_,Run128.sixRun x,srv.2.2.1⟩
  have paid := Relative225.price C _ _ _ ex keys Coupling.cost.2.1 3 basic
  exact ⟨srv,paid.2.1.mpr (capacity C hc),ex,srv.2.2.2.2.2.1,Coupling.cost.2.1,paid⟩

theorem relative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j p q : Bool) :
    (∃ z, Executes step (test p q) (joined (ready (cross i j))) z) ↔
      ((p = q) ↔ i ≠ j) := by
  have e := (runProducts C hc hr i j).2.2.1
  rw [sourceCriterion _ _ (factors i j) rfl e]
  cases i <;> cases j <;> cases p <;> cases q <;> decide +kernel

theorem sameFieldInputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    let s := ready (cross i j)
    s.1.2 = seed 0 (-4) 0 (if i = j then 4 else -4) ∧
    s.1.1 = (flatFinish named83).1.1 ∧ s.2 = (flatFinish named83).2 := by
  intro s
  have h := afterService _ _ (factors i j) rfl (runProducts C hc hr i j).2.2.1
  refine ⟨?_,?_,rfl⟩
  · unfold s
    rw [h]
    cases i <;> cases j <;> rfl
  · funext r
    change Function.update (fun _ => false) (TiedGrid.pairRec (0,0) site false) true r =
      decide (r = TiedGrid.pairRec (0,0) site false)
    by_cases e : r = TiedGrid.pairRec (0,0) site false
    · subst r
      simp
    · rw [Function.update_of_ne e,decide_eq_false e]

end Seeker.Fork240
