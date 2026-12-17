/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_one_original_north_writer_tests_the_joint_answer_after_the_arrivals_are_lost
title: The same northern making and reread test the surviving joint answer after both alternatives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The same northern making and reread test the surviving joint answer after both alternatives. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_second_way_making_loses_the_arrivals_under_both_first_way_timings

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

open APFPaper6.TwoWaysGrid (the_rule_for_the_second_way_carries_a_pair_as_a_pair)

theorem advance (e : Bool) :
    Executes step Coupling.three (finish e) (both (shape e) (lap live)) := by
  have k : right (pairF (shape e) live) = pairF (shape e) (lap live) := by
    unfold right lap
    rw [the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair]
  unfold both
  rw [← k]
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem northTest :
    gainPair false (pairF (shape true) (lap live) north north) ≠ zeroJ ∧
    gainPair false (pairF (shape false) (lap live) north north) = zeroJ := by
  unfold pairF
  rw [atNorth.1,atNorth.2,northWave]
  decide

theorem northGuard :
    Executes step probe (finish true) northEnd ∧
    ∀ z, ¬ Executes step probe (finish false) z := by
  have bit := stillPaid north (Or.inr (Or.inl rfl))
  constructor
  · have k := overwrite (F := pairF (shape true) (lap live)) (x := book) bit northTest.1 rfl
    have rd : Executes step (checkAt north) northEnd northEnd :=
      ⟨_,⟨bit,rfl⟩,rfl⟩
    exact (executes_append step Coupling.three _ _ _).mpr ⟨_,advance true,
      (executes_append step (.single (writer north)) _ _ _).mpr ⟨northEnd,⟨_,k,rfl⟩,rd⟩⟩
  · intro z h
    obtain ⟨x,g,k⟩ := (executes_append step Coupling.three _ _ _).mp h
    have eq := (Seeker.Pair083.reached83 _ g).symm.trans
      (Seeker.Pair083.reached83 _ (advance false))
    subst x
    obtain ⟨_,⟨run,_⟩,_⟩ := k
    exact run northTest.2

theorem task (C : NNReal) (hr : Respects C) (p : V3) (h : src p) (F : JField) :
    servedAt C hr p (carry book F) := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact secondUpdate C hr p h z fifthKey key extraField F stillPaid

end Seeker.Joint203
