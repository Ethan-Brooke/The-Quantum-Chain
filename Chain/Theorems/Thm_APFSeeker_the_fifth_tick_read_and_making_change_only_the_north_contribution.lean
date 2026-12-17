/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_fifth_tick_read_and_making_change_only_the_north_contribution
title: The lower input is fixed and the upper input alone changes the sum while two decompositions agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The lower input is fixed and the upper input alone changes the sum while two decompositions agree. Supplied original receiver only.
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

theorem fixedLeft (b : Option Bool) :
    fromO (wave b) = ((0,-64),(0,0)) ∧ fromN (wave b) = ((near b,0),(0,0)) ∧
    wave b hub site ≠ zeroJ ∧ wave b hub north ≠ zeroJ := by
  rcases b with _|(_|_) <;> decide +kernel

theorem actualSum (b : Option Bool) :
    tickSecond 1 (wave b) hub middle = (⟨0,-64,near b,0⟩,Joint203.blank) := by
  rcases b with _|(_|_) <;> decide +kernel

theorem splits :
    members (wave none) = (⟨0,64,32,0⟩,⟨0,-128,64,0⟩) ∧
    members (wave (some true)) = (⟨0,-32,32,0⟩,⟨0,-32,32,0⟩) ∧
    members (wave (some false)) = (⟨0,0,0,0⟩,⟨0,-64,64,0⟩) := by
  decide +kernel

theorem incoming (b : Option Bool) :
    APFSib.Undoing.famSum [(members (wave b)).1,(members (wave b)).2] = (tickSecond 1 (wave b) hub middle).1 := by
  rw [actualSum]
  rcases b with _|(_|_)
  · rw [splits.1]; rfl
  · rw [splits.2.2]; rfl
  · rw [splits.2.1]; rfl

end Seeker.Fixed204
