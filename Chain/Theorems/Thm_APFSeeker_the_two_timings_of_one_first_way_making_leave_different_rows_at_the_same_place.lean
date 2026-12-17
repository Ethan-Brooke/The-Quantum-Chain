/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_two_timings_of_one_first_way_making_leave_different_rows_at_the_same_place
title: The same first address can be made at either cut and its nine ticks retain two distinct answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The same first address can be made at either cut and its nine ticks retain two distinct answers. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoJointReadingsAfterTheIndividualArrivalsAreLost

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

theorem pulseOpen (e : Bool) :
    MarkWorld.SideOpen false (MarkGrid.tickField 1 (startOne e) spot) := by
  cases e <;> unfold MarkWorld.SideOpen <;> first | exact Or.inl (by decide +kernel) | exact Or.inr (by decide +kernel)

theorem atHome : shape true site = ⟨2,0,0,4⟩ ∧ shape false site = ⟨0,0,0,4⟩ := by
  decide +kernel

theorem atNorth : shape true north = ⟨0,-1,2,0⟩ ∧ shape false north = blank := by
  decide +kernel

theorem nonemptyOne (e : Bool) : shape e site ≠ blank := by
  cases e
  · rw [atHome.2]; decide
  · rw [atHome.1]; decide

theorem inputs (b : Bool) :
    inbound b site ≠ blank ∧ inbound b north ≠ blank := by
  cases b
  · simp only [inbound,rowsB.1,rowsB.2]; decide
  · simp only [inbound,rowsA.1,rowsA.2]; decide

theorem middleRow (b : Bool) : row b middle = ⟨0,-128,128,0⟩ :=
  congrArg Prod.fst (Shared202.sum b).1

theorem atEdge (b : Bool) : lastRow b fifthPlace = ⟨0,0,0,-256⟩ :=
  congrArg Prod.fst (edge b)

theorem northWave : lap live north = ⟨0,-256,256,0⟩ := by decide +kernel

end Seeker.Joint203
