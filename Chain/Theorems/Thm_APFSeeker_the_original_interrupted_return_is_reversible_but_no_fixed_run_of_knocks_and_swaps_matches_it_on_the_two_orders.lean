/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_the_original_interrupted_return_is_reversible_but_no_fixed_run_of_knocks_and_swaps_matches_it_on_the_two_orders
title: The timed reflection is an involution on the paid sector but disagrees with every one fixed run on these orders
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The timed reflection is an involution on the paid sector but disagrees with every one fixed run on these orders. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_side_operation_on_every_reached_phase_pair_keeps_the_original_service_and_bill

set_option autoImplicit false

namespace Seeker.Setting282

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Seeker.Reflection193 (flipRoom flipWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem reflection (h : served C hr b w s a) :
    served C hr b (w.append flipWord) (flipRoom s) (1-a.1,a.2) ∧
    joined C hr b w ((w.append flipWord).append flipWord) s (flipRoom (flipRoom s)) := by
  obtain ⟨l,g⟩ := flipPaid h
  obtain ⟨r,f⟩ := flipPaid l
  rw [sub_sub_cancel] at r
  exact ⟨l,Own281.samePhase h r (f.trans g).symm⟩

theorem miss : ∀ (e : Bool) (d : Pair),
    ¬(Own281.rotate e d (0,3) = (1,3) ∧ Own281.rotate e d (3,0) = (2,0)) := by
  decide +kernel

theorem mismatch {u v : LocalWord} {x y : Room}
    (h : Distinction C hr b u v x y) (t : List Own281.Move) :
    ¬(residual C (Own281.run t x) = residual C (flipRoom x) ∧
      residual C (Own281.run t y) = residual C (flipRoom y)) := by
  rintro ⟨l,r⟩
  have f : Own281.turns t (0,3) = (1,3) :=
    Frame194.recover (Own281.runPaid h.1 t) (reflection h.1).1 l
  have g : Own281.turns t (3,0) = (2,0) :=
    Frame194.recover (Own281.runPaid h.2.1 t) (reflection h.2.1).1 r
  obtain ⟨e,d,k⟩ := Own281.normal t
  exact miss e d ⟨(k _).symm.trans f,(k _).symm.trans g⟩

end Seeker.Setting282
