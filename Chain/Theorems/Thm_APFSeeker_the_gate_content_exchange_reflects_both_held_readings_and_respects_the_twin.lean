/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_gate_content_exchange_reflects_both_held_readings_and_respects_the_twin
title: The same gate exchange gives the two held reflections and respects the twin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The same gate exchange gives the two held reflections and respects the twin. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_wire_exchanges_whole_gate_contents_with_the_feedback_and_places_fixed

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

theorem onRing (s : Room) (i : Fin 2) :
    context89 (insideEnd s).2 i = reorder exchangeGate (context89 s.2 i) := by
  apply Prod.ext
  · fin_cases i <;> rfl
  · funext j
    have place : ∀ k l, slots (Timed150.j k l) = Timed150.j k (exchangeGate l) := by
      decide +kernel
    change (context89 (insideEnd s).2 i).2 j = (context89 s.2 i).2 (exchangeGate j)
    exact (Timed150.rawGate i j (insideEnd s)).symm.trans
      ((congrArg (fun t : Fin 18 => value (s.2.2 t)) (place i j)).trans
        (Timed150.rawGate i (exchangeGate j) s))

theorem exchangeHeld (p : Fin 4) : reorder exchangeGate (held p) = held (-p) := by
  have a : ∀ q : Fin 4, input q = input (-q) := by decide
  have g : ∀ (q : Fin 4) (i : Fin 8), eight q (exchangeGate i) = eight (-q) i := by
    decide +kernel
  exact Prod.ext (a p) (funext (g p))

theorem respectsTwin (x : Stage) :
    reorder exchangeGate (twin x) = twin (reorder exchangeGate x) := by
  apply Prod.ext
  · rfl
  · funext i
    have t : ∀ j, mate (exchangeGate j) = exchangeGate (mate j) := by decide +kernel
    exact congrArg x.2 (t i)

end Seeker.Orient283
