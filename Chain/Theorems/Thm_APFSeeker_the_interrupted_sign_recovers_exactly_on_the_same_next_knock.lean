/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_interrupted_sign_recovers_exactly_on_the_same_next_knock
title: Resuming the next complete knock after an interrupted input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 coverage, the interrupted input and the two low held starts of Seeker 191.
statement: A common complete knock recovers the ordinary next gates on both starts exactly for the positive pulse. The earlier cuts are distinct and unsettled. Two and three high steps differ only at mark six.
-/
import Theorems.Thm_APFSeeker_the_first_sign_detects_feedback_from_the_last_pair

set_option autoImplicit false

namespace Seeker.Withdraw191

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

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


theorem resumeLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    (predict w (pulse 2) 3 = true ↔
      respond w (respond w (eight 0) (pulse 2)) [1,1,1,1] = respond w (eight 0) [1,1,1,1] ∧
      respond w (respond w (eight 2) (pulse 2)) [1,1,1,1] = respond w (eight 2) [1,1,1,1]) := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem unsettledLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    let x := respond w (eight 0) (pulse 1)
    let y := respond w (eight 2) (pulse 1)
    x ≠ y ∧ APFSib.EightMarks.step w false x ≠ x ∧ APFSib.EightMarks.step w false y ≠ y := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem sixthLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    predict w [1,1] 6 = true ∧ predict w [1,1,1] 6 = false ∧
    ∀ i : Fin 8, i ≠ 6 → predict w [1,1] i = predict w [1,1,1] i := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

end Seeker.Withdraw191
