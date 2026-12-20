/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_four_short_controls_characterize_the_whole_one_bit_observation_law
title: The four controls per phase force the full one-bit report and all three source inputs are essential
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The four controls per phase force the full one-bit report and all three source inputs are essential. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_bit_reporting_completed_turns_forces_the_immediate_response_on_the_live_outputs

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

theorem latchTable (f : Rule) (h : endpoints f) (a x y b : Bool) :
    f a x y b = (b || (a != (x == y))) := by
  rw [(uniqueRule f).mp h]
  rfl

theorem needsThree (f : Rule) (h : endpoints f) :
    f false false false false ≠ f true false false false ∧
    f false false false false ≠ f false true false false ∧
    f false false false false ≠ f false false true false ∧
    f true false false false ≠ f true false false true := by
  rw [(uniqueRule f).mp h]
  decide +kernel

theorem fullRule (f : Rule) :
    endpoints f ↔ ∀ p : Fin 4, ∀ b : Bool,
      readAt f (held p) b = b ∧ cycleRead f p b = true := by
  constructor
  · exact fun h p b => ⟨quiet f h p b,allCycles f h p b⟩
  · intro h p
    exact ⟨(h p false).1,(h p false).2,
      ((h _ _).1).trans (h p false).2,(h _ _).2⟩

theorem cannotKeepAll (f : Rule) (h : endpoints f) (p : Fin 4) :
    ¬Function.Injective (readAt f (sample p 0)) := by
  intro inj
  exact Bool.false_ne_true (inj ((immediate f h p false).trans (immediate f h p true).symm))

end Seeker.Raw288
