/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_an_interrupted_return_reverses_the_phase_order_with_the_output_positions_fixed
title: One relative return reverses the cycle while preserving every original continuation on repeating it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: One relative return reverses the cycle while preserving every original continuation on repeating it. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_finite_relative_schedule_executes_and_each_settled_return_retains_the_complete_task
import Theorems.Thm_APFSeeker_settling_from_two_adjacent_phases_forces_a_rotation_or_a_reflection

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

open Seeker.Revive192 (follow side consDrive)
open APFSib.EightMarks (e4Net)

theorem levels (u : List Bool) (a d : Bool) (x : Fin 8 → Bool) :
    play (pulses d u) (xor a d,x) =
      (xor a (side d u),follow e4Net x (u.map (fun j => xor a j))) := by
  induction u generalizing d x with
  | nil => rfl
  | cons c v ih =>
    rw [side,List.map_cons,consDrive,APFSib.EightMarks.e4Net_step_is_eightStep]
    have e := ih c (eightStep (xor a c) x)
    cases a <;> cases d <;> cases c <;> exact e

theorem reversed (p : Fin 4) : play interrupt (held p) = held (1-p) := by
  obtain ⟨h,s,_⟩ := Source190.both.1
  obtain ⟨k,t⟩ := (Reflection193.exactFlip e4Net h s).mpr rfl p
  have z := levels Reflection193.flipLevels (input p) false (eight p)
  rw [show xor (input p) false = input p by cases input p <;> rfl,k,t] at z
  exact z

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem backward (h : served C hr b w s a) :
    served C hr b (w.append (program interrupt)) (finish interrupt s) (1-a.1,a.2) :=
  paid h interrupt (reversed a.1)

/-- The older word uses an unconditional feedback turn. Its reached room
    and the guarded implementation here agree on all continuation readings. -/
theorem ordinary (h : served C hr b w s a) :
    joined C hr b (w.append Reflection193.flipWord) (w.append (program interrupt))
      (Reflection193.flipRoom s) (finish interrupt s) := by
  obtain ⟨p,g⟩ := flipPaid h
  exact Own281.samePhase p (backward h) (g.trans (many interrupt s (h.2.1 0)).2.2.1.symm)

theorem twice (h : served C hr b w s a) :
    joined C hr b w ((w.append (program interrupt)).append (program interrupt))
      s (finish interrupt (finish interrupt s)) := by
  have u := backward h
  have v := backward u
  rw [sub_sub_cancel] at v
  have f := (many interrupt s (h.2.1 0)).2.2.1
  have g := (many interrupt (finish interrupt s) (u.2.1 0)).2.2.1
  exact Own281.samePhase h v (g.trans f).symm

end Seeker.Orient283
