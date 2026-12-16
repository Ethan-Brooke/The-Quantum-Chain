/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_first_sign_survives_exactly_when_every_original_contact_is_present
title: The first sign and the least recoverable drawing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The simultaneous labelled NOR family with all ordinary traces and the half turn. Drawings are ordered by inclusion at each gate, including the drive contact.
statement: Recoverability on the interrupted cycle is equivalent to containing every E4 contact. E4 is the least such drawing. A strict extension has the same recovery property.
-/
import Theorems.Thm_APFSeeker_the_interrupted_sign_recovers_exactly_on_the_same_next_knock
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


theorem containsOriginal (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    predict w (pulse 2) 3 = true ↔ ∀ i, e4Net i ⊆ w i := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h hs
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem least (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    (respond w (respond w (eight 0) (pulse 2)) [1,1,1,1] = respond w (eight 0) [1,1,1,1] ∧
     respond w (respond w (eight 2) (pulse 2)) [1,1,1,1] = respond w (eight 2) [1,1,1,1]) ↔
    ∀ i, e4Net i ⊆ w i :=
  (resumeLaw w h hs).symm.trans (containsOriginal w h hs)

theorem minimal (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight)
    (on : predict w (pulse 2) 3 = true)
    (min : ∀ v : Net 8, ordinary v → HalfTurn v eight → predict v (pulse 2) 3 = true →
      (∀ i, v i ⊆ w i) → v = w) :
    w = e4Net := by
  obtain ⟨a,b,_⟩ := Source190.both.1
  exact (min e4Net a b (by decide +kernel) ((containsOriginal w h hs).mp on)).symm

theorem strictExtension : ∃ w : Net 8, ordinary w ∧ HalfTurn w eight ∧
    predict w (pulse 2) 3 = true ∧ (∀ i, e4Net i ⊆ w i) ∧ w ≠ e4Net := by
  let w := drawing {none,some 7} {some 0,some 2,some 5} {some 1,some 7}
  refine ⟨w,?_,⟨Source190.opposite,?_,?_⟩,?_,?_,?_⟩
  · intro c
    refine ⟨?_,fun t => ?_⟩
    · fin_cases c <;> unfold w <;> decide +kernel
    · fin_cases c <;> fin_cases t <;> unfold w <;> decide +kernel
  · intro i
    fin_cases i <;> unfold w <;> decide +kernel
  · decide +kernel
  · unfold w
    decide +kernel
  · unfold w
    decide +kernel
  · intro eq
    have bad : w 1 ≠ e4Net 1 := by unfold w; decide +kernel
    exact bad (congrFun eq 1)

end Seeker.Withdraw191
