/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_the_same_contact_stores_the_first_low_response_and_fixes_every_pair_at_rest
title: The unfinished response advances the partner one phase and the completed response leaves it still
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The unfinished response advances the partner one phase and the completed response leaves it still. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_any_shared_sequence_of_knocks_and_exchanges_the_partner_decides_what_survives
import Theorems.Thm_APFSeeker_the_second_ring_can_finish_its_response_without_changing_the_first_rings_raw_endpoint

set_option autoImplicit false

namespace Seeker.Raw286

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
open Seeker.Response284

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r q : Stage} {p : Fin 4}

theorem stages (p : Fin 4) :
    finishOther (load earlyStage (held p)) = held (p+1) ∧
    finishOther (held p) = held p ∧ pulse (held p) = false := by
  fin_cases p <;> refine ⟨Prod.ext rfl ?_,Prod.ext rfl ?_,rfl⟩
  all_goals funext i; fin_cases i <;> rfl

theorem onRest {i : Fin 4} (h : served C hr b w s (i,p)) :
    served C hr b (w.append remember) (saved s) (i,p) ∧
    joined C hr b w (w.append remember) s (saved s) := by
  have a := receiving (fromHeld h)
  rw [stutter,load,(stages i).2.2,if_neg (by decide : ¬false = true),(stages p).2.1] at a
  exact ⟨asHeld a, Own281.samePhase h (asHeld a) (intact s).2.symm⟩

theorem onEarly (h : served C hr b w s (1,p)) :
    served C hr b ((earlier w).append remember) (saved (begun s)) (2,p+1) ∧
    APFMark.Inside.firstOf (saved (begun s)).2 = APFMark.Inside.firstOf (after 0 s).2 := by
  have a := receiving (openRun h)
  rw [settleFirst.1,(stages p).1] at a
  have raw := (intact (begun s)).1
  rw [exactReturn] at raw
  exact ⟨asHeld a,raw⟩

theorem onLate (h : served C hr b w s (1,p)) :
    served C hr b ((later w).append remember) (saved (after 0 s)) (2,p) :=
  (onRest (asHeld (lateRun h))).1

theorem aliasing (h : served C hr b w s (1,p)) :
    let m := later (w.append (nativeWord 1))
    let y := after 0 (after 1 s)
    served C hr b (m.append remember) (saved y) (2,p+1) ∧
    joined C hr b ((earlier w).append remember) (m.append remember)
      (saved (begun s)) (saved y) := by
  have a := (onEarly h).1
  have d := onLate (p := p+1) (secondPaid h)
  exact ⟨d,Own281.samePhase a d ((intact (begun s)).2.trans
    (intact (after 0 (after 1 s))).2.symm)⟩

end Seeker.Raw286
