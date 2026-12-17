/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_connected_ten_marks_have_all_five_ring_properties
title: The ten-mark control obeys the same five ring conditions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's predicates and the four held states in the binary example. The added positions remain dark on ordinary knocks.
statement: The two extra positions turn elsewhere. The driven four-cycle, sign decoding, one change per ordinary step and exact half-turn renaming all hold.
-/
import Definitions.Def_APFSeeker_TheTwoExtraCrossesOnTheServedSignExperiment

set_option autoImplicit false

namespace Seeker.Origin188

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



open APFSib.EightMarks (inputAt Halves QuarterTurns OneAtATime HalfTurn ReadByTwo MeetsAll)

theorem fixed (c : Fin 4) : APFSib.EightMarks.step wider (inputAt c) (lifted c) = lifted c := by
  fin_cases c <;> decide +kernel

theorem four (c : Fin 4) :
    APFSib.EightMarks.run wider (inputAt (c+1)) (lifted c) 4 = lifted (c+1) := by
  fin_cases c <;> decide +kernel

theorem rests (c : Fin 4) (t : ℕ) (ht : 4 ≤ t) :
    APFSib.EightMarks.run wider (inputAt (c+1)) (lifted c) t = lifted (c+1) := by
  induction t, ht using Nat.le_induction with
  | base => exact four c
  | succ t _ ih =>
    exact (Function.iterate_succ_apply' _ _ _).trans
      ((congrArg (APFSib.EightMarks.step wider (inputAt (c+1))) ih).trans (fixed _))

theorem one : OneAtATime wider lifted := by
  intro c t
  rcases Nat.lt_or_ge t 4 with ht | ht
  · interval_cases t <;> fin_cases c <;> decide +kernel
  · rw [rests c (t+1) (by omega),rests c t ht]
    simp

theorem half : HalfTurn wider lifted := by
  refine ⟨⟨![4,5,3,2,0,1,7,6,9,8], ![4,5,3,2,0,1,7,6,9,8], by decide, by decide⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro c i
    fin_cases c <;> fin_cases i <;> rfl

theorem five : Halves wider lifted ∧ ReadByTwo lifted 3 7 ∧ QuarterTurns lifted 3 7 ∧
    OneAtATime wider lifted ∧ HalfTurn wider lifted := by
  refine ⟨⟨fixed,fun c => ⟨4,four c⟩,3,by decide,by decide⟩,⟨by decide,by decide⟩,?_,one,half⟩
  unfold QuarterTurns
  decide

theorem meets : MeetsAll wider := ⟨lifted,3,7,five⟩

theorem heldOnly (a : Bool) :
    ∀ x : Ten, APFSib.EightMarks.step wider a x = x →
      ∃ c : Fin 4, a = inputAt c ∧ x = lifted c := by
  cases a <;> decide +kernel

end Seeker.Origin188
