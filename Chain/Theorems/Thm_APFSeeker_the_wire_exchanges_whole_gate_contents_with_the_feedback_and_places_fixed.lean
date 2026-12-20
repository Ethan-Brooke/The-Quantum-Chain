/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_wire_exchanges_whole_gate_contents_with_the_feedback_and_places_fixed
title: Exchange three pairs of gate contents on each ring with an empty standalone kept set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Exchange three pairs of gate contents on each ring with an empty standalone kept set. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AFixedExchangeOfGateContentsAtTheTwoOriginalRingPlaces

set_option autoImplicit false

namespace Seeker.Orient283

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem insideRuns (s : Room) : Executes step insideWord s (insideEnd s) := by
  refine ⟨insideEnd s,⟨trivial,Prod.ext rfl (Prod.ext ?_ ?_)⟩,rfl⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem unchanged (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims inside m) = Raw280.side i m := by
  fin_cases i <;> rfl

theorem noKey : charge insideWord = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators inside) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,hi,m,h⟩ := Finset.mem_filter.mp e
    exact h (unchanged m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators inside)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators inside)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]

end Seeker.Orient283
