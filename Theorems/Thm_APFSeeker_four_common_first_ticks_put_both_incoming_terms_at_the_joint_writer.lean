/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_four_common_first_ticks_put_both_incoming_terms_at_the_joint_writer
title: A common four tick first flight at the midpoint converts the two arriving contributions to opposed entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: A common four tick first flight at the midpoint converts the two arriving contributions to opposed entries. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AMidpointPairMakingAndTheReturnToTheHub

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

theorem atMiddle (b : Option Bool) (p : V3) :
    tickSecond 1 (wave b) p middle =
      onlyAtJ hub middle (jointRow (near b)) p middle := by
  by_cases h : p = hub
  · subst p
    rw [actualSum]
    simp [onlyAtJ,jointRow]
  · rw [zeroTick 1 (offHub b h)]
    simp [onlyAtJ,h]

theorem column {F G : JField} (k : Fin 3)
    (h : ∀ p, F p middle = G p middle) (p : V3) :
    tickFirst k F p middle = tickFirst k G p middle := by
  simp only [tickFirst,MarkGrid.tickField,h]

theorem crossingField (b : Option Bool) :
    bring (wave b) middle middle =
      (⟨-64,0,0,-(near b)⟩,⟨0,64,-(near b),0⟩) := by
  have e := column 1 (column 0 (column 2 (column 1 (atMiddle b)))) middle
  unfold bring left
  rw [e]
  rcases b with _|(_|_) <;> decide +kernel

theorem pairValue (b : Option Bool) :
    gainPair false (bring (wave b) middle middle) = stripe (near b) := by
  rw [crossingField]
  rfl

theorem pairLive (b : Option Bool) :
    gainPair false (bring (wave b) middle middle) ≠ zeroJ := by
  rw [pairValue]
  rcases b with _|(_|_) <;> decide

theorem lineRun (b : Option Bool) :
    Executes step lineIn (arrival b) (crossing b) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

end Seeker.Joint205
