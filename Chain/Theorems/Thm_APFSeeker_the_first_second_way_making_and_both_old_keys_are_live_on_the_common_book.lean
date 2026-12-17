/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_first_second_way_making_and_both_old_keys_are_live_on_the_common_book
title: The original launch supplies the common second way input with the two older addresses still paid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The original launch supplies the common second way input with the two older addresses still paid. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSecondWayRoutesThroughTheSameAddress

set_option autoImplicit false

namespace Seeker.Fixed204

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

theorem startedRun : Executes step send ready source := by
  have k : TwoWays.secondOpen false (tickSecond 1 again hub Joint203.spot) := by
    unfold TwoWays.secondOpen
    left
    exact Or.inr (by decide +kernel)
  have e : Function.update other.1.1 startKey true startKey = true := Function.update_self ..
  exact ⟨_,⟨trivial,rfl⟩,_,⟨⟨hub,k⟩,rfl⟩,_,⟨e,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem pairPaid (p : V3) (h : src p) : source.1.1 (pairKey p) = true := by
  have ne : pairKey p ≠ startKey := by intro e; nomatch e
  change Function.update other.1.1 startKey true (pairKey p) = true
  rw [Function.update_of_ne ne,fifthEntry p h]

theorem prevPaid : source.1.1 fifthKey = true := by
  have ne : fifthKey ≠ startKey := by decide
  change Function.update other.1.1 startKey true fifthKey = true
  rw [Function.update_of_ne ne,paidP]

theorem fifthOn : Function.update source.1.1 fifthKey true = source.1.1 := by
  funext k
  by_cases h : k = fifthKey
  · rw [h,Function.update_self,prevPaid]
  exact Function.update_of_ne h ..

theorem canFilter : TwoWays.secondOpen false (atFive hub fifthPlace) := by
  unfold TwoWays.secondOpen
  left
  exact Or.inl (by decide +kernel)

theorem canReset : gainPair false (atSix false hub hub) ≠ zeroJ := by decide +kernel

end Seeker.Fixed204
