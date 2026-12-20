/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_the_two_held_drive_signs_recover_the_correctly_timed_answer
title: The two held drive signs recover the correctly timed answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: The two held drive signs recover the correctly timed answer. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneBinaryContactWithBothHeldDriveSigns

set_option autoImplicit false

namespace Seeker.Switch295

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

theorem localTiming (a : Pair) : timing (view a) = Interface149.input a.2 := by
  rw [fromProduct]
  exact (show ∀ j : Fin 4, decide (j.val % 2 = 1) = Interface149.input j by decide) a.2

theorem simulates (a : Pair) :
    answers (one (timing (view a))) a = [indicator a] := by
  rw [localTiming]
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem complement (a : Pair) : indicator (jPhase (jPhase a)) = !indicator a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem resolvedByOne (a d : Pair) :
    view a = view d ∧ indicator a = indicator d ↔ a = d := by
  refine ⟨fun h => ?_,?_⟩
  · rcases (Track294.viewIff a d).mp h.1 with e|e
    · exact e.symm
    · have eq := h.2
      rw [e,complement] at eq
      cases z : indicator a <;> rw [z] at eq <;> contradiction
  · rintro rfl
    exact ⟨rfl,rfl⟩

end Seeker.Switch295
