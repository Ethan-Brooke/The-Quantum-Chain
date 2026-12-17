/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_first_sign_detects_feedback_from_the_last_pair
title: Feedback from the last pair, duration discrimination and survival of opposite starts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 ordinary coverage and the two low held starts of the same four-stage drawing.
statement: For covered networks a positive pulse test detects a returning wire and an eight-mark cycle. It is equivalent to telling two high durations apart and the opposite low starts do not merge exactly in this case.
-/
import Definitions.Def_APFSeeker_InterruptionsOfTheKnockOnTheFirstRing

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


theorem feedbackLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    (predict w (pulse 2) 3 = true ↔
      ∃ i : Fin 8, i ≠ 6 ∧ i ≠ 7 ∧ (some 6 ∈ w i ∨ some 7 ∈ w i)) ∧
    (predict w (pulse 2) 3 = true ↔
      some 7 ∈ w 0 ∧ some 0 ∈ w 2 ∧ some 2 ∈ w 1 ∧ some 1 ∈ w 6 ∧
      some 6 ∈ w 4 ∧ some 4 ∈ w 3 ∧ some 3 ∈ w 5 ∧ some 5 ∈ w 7) := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem durationLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    (predict w (pulse 2) 3 = true ↔
      predict w [1,1,0,0] 3 ≠ predict w [1,1,1,0,0] 3) ∧
    predict w [1,1,0,0] 3 = predict w (pulse 2) 3 ∧
    predict w [1,1,1,0,0] 3 = false := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem mergeLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    (predict w (pulse 2) 3 = false ↔
      respond w (eight 0) (pulse 2) = respond w (eight 2) (pulse 2)) ∧
    (predict w (pulse 2) 3 = false →
      respond w (eight 0) (pulse 2) = (fun _ => false)) := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

end Seeker.Withdraw191
