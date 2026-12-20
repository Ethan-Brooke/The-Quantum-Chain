/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_the_fixed_side_operation_on_every_reached_phase_pair_keeps_the_original_service_and_bill
title: The installed action rests or advances each ring on the original paid sector and respects the opposite phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The installed action rests or advances each ring on the original paid sector and respects the opposite phases. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_four_update_runs_execute_the_installed_own_step_on_the_actual_rings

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

theorem phases (a : Bool) (p : Fin 4) :
    ownStep a (input p,eight p) = (input (onRing a p),eight (onRing a p)) := by
  cases a <;> fin_cases p <;> apply Prod.ext
  all_goals first | rfl | (funext i; fin_cases i <;> rfl)

theorem targetSide (a : Bool) (p : Fin 4) : input (onRing a p) = a :=
  congrArg Prod.fst (phases a p).symm

theorem opposite (a : Bool) (p : Fin 4) : onRing a (p+2) = onRing a p + 2 := by
  cases a <;> fin_cases p <;> rfl

theorem settingPair (a : Setting) (p : Pair) (s : Room)
    (lit : ∀ i, value (s.2.1 i) = true) (h : paired s p) :
    paired (endRoom a s) (onPair a p) := by
  constructor
  · change context89 (endRoom a s).2 0 = (input (onRing (a 0) p.1),eight (onRing (a 0) p.1))
    rw [exactAction a s lit]
    exact (congrArg (ownStep (a 0)) h.1).trans (phases _ _)
  · change context89 (endRoom a s).2 1 = (input (onRing (a 1) p.2),eight (onRing (a 1) p.2))
    rw [exactAction a s lit]
    exact (congrArg (ownStep (a 1)) h.2).trans (phases _ _)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem paid (h : served C hr b w s a) (z : Setting) :
    served C hr b (w.append (word z)) (endRoom z s) (onPair z a) := by
  obtain ⟨r,f,g,l⟩ := execute z s
  have cheap : charge (word z) ⊆ keys := by rw [f]; exact Finset.empty_subset _
  have lit : ∀ i, value ((endRoom z s).2.1 i) = true := by
    rw [l]
    exact h.2.1
  have task := Series150.keepsTask C hr s (endRoom z s) g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 r cheap task,lit,settingPair z a s h.2.1 h.2.2⟩

end Seeker.Setting282
