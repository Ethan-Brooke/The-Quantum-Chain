/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_first_output_selects_the_same_rearrangement_of_both_rings
title: The first output selects the same rearrangement of both rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The first output selects the same rearrangement of both rings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_gate_pairing_is_a_half_turn_and_the_common_choice_preserves_both_readings

set_option autoImplicit false

namespace Seeker.Fold296

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem firstAction (s : Room) :
    context89 (result s).2 0 =
      arrange (value (s.2.2 4)) (context89 s.2 0) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem secondAction (s : Room) :
    context89 (result s).2 1 =
      arrange (value (s.2.2 4)) (context89 s.2 1) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem action (h : paired s a) : paired (result s) (select a) := by
  have key : value (s.2.2 4) = eight a.1 3 := congrFun (congrArg Prod.snd h.1) 3
  obtain ⟨l,r⟩ := h
  unfold Prepare150.atPhase at l r
  unfold paired Prepare150.atPhase
  rw [firstAction,secondAction,key,l,r,table,table]
  unfold select half jPhase
  cases eight a.1 3 <;> exact ⟨rfl,rfl⟩

end Seeker.Fold296
