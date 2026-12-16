/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_any_renaming_compatible_with_the_ordinary_states_gives_the_twenty_choices
title: Coverage from ordinary observations and the held half turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: R201 and the four labelled states. Each of eight columns has a different held history.
statement: An unknown renaming is determined. Even allowing any number of incoming sources, five choices times two times two cover all such drawings.
-/
import Theorems.Thm_APFSeeker_the_twenty_ordinary_transitions_are_actual_knock_readings
import Theorems.Thm_APFSeeker_the_ordinary_readings_bound_the_sources_of_each_cross
import Theorems.Thm_APFSeeker_thirteen_input_steps_select_the_original_sign_drawing

set_option autoImplicit false

namespace Seeker.Source190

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


theorem renameAt (σ : Equiv.Perm (Fin 8)) (hs : ∀ c i, eight (c+2) (σ i) = eight c i) :
    σ = opposite := by
  have tag : ∀ i j : Fin 8, (∀ c : Fin 4, eight (c+2) j = eight c i) → j = opposite i := by
    decide +kernel
  apply Equiv.ext
  intro i
  exact tag _ _ (fun c => hs c i)

theorem covered (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    w 0 ∈ possible 0 ∧ w 1 ∈ possible 1 ∧ w 6 ∈ possible 6 ∧
    w = drawing (w 0) (w 1) (w 6) := by
  obtain ⟨σ,keep,exchange⟩ := symm
  have eq := renameAt σ exchange
  subst σ
  have fits (i : Fin 8) := remaining _ i (observations w h i)
  refine ⟨fits 0,fits 1,fits 6,?_⟩
  have two : w 2 = {some 0, some 3} := by simpa [possible] using fits 2
  have three : w 3 = {some 2, some 4} := by simpa [possible] using fits 3
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact two
  · exact three
  · exact keep 0
  · exact keep 1
  · rfl
  · exact keep 6

theorem oneQuestion (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    predict w returnTest 3 = true ↔ w = e4Net := by
  obtain ⟨ha,hb,hd,eq⟩ := covered w h symm
  rw [eq]
  exact single _ _ _ ha hb hd

end Seeker.Source190
