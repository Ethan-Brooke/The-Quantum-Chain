/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_one_positive_pulse_requires_the_entire_low_response_to_a_sign_turn
title: The single pulse is equivalent to the whole response after the isolated turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The ordinary transitions, their half turn and the immediate suppression lemma for one lit mark.
statement: In the specified labelled grammar, the high-low-low answer forces and is forced by agreement of every subsequent low vector after the sign intervention.
-/
import Theorems.Thm_APFSeeker_any_renaming_compatible_with_the_ordinary_states_gives_the_twenty_choices
import Theorems.Thm_APFSeeker_lighting_one_sign_at_rest_suppresses_just_its_listeners
import Theorems.Thm_APFSeeker_the_short_pulse_detects_which_sign_has_an_immediate_return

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


theorem original (u : List (Fin 3)) : predict e4Net u = run (eight 0) u := by
  have cmd : command e4Net = (fun c x => op c x) := by
    funext c x
    fin_cases c
    · exact APFSib.EightMarks.e4Net_step_is_eightStep false x
    · exact APFSib.EightMarks.e4Net_step_is_eightStep true x
    · rfl
  unfold predict
  rw [cmd]
  rfl

theorem connection (w : Net 8) (h : ordinary w) (s : HalfTurn w eight) :
    (predict w [1,0,0] 3 = true ↔ predict w [2,0] 0 = false) ∧
    (predict w [1,0,0] 3 = true ↔ some 7 ∈ w 0) ∧
    (predict w [1,0,0] 3 = true ↔ some 6 ∈ w 4) ∧
    predict w [2,0,0,0] 3 = !(predict w [1,0,0] 3) := by
  obtain ⟨a,b,d,e⟩ := covered w h s
  have out := pulse _ _ _ a b d
  rw [← e] at out
  exact ⟨out.1.trans (contact w h).symm,out.1,out.2.1,out.2.2.1⟩

theorem sameResponse (w : Net 8) (h : ordinary w) (s : HalfTurn w eight) :
    predict w [1,0,0] 3 = true ↔
      ∀ k : ℕ, predict w (2 :: List.replicate k 0) =
        run (eight 0) (2 :: List.replicate k 0) := by
  obtain ⟨a,b,d,e⟩ := covered w h s
  have out := pulse _ _ _ a b d
  rw [← e] at out
  constructor
  · intro high k
    obtain ⟨one,two,dark⟩ := out.2.2.2.1 (out.1.mp high)
    obtain ⟨lo,hi⟩ := out.2.2.2.2
    match k with
    | 0 => rfl
    | 1 => exact one
    | 2 => exact two
    | n+3 =>
      have advance (t : ℕ) :
          predict w (2 :: List.replicate (t+3) 0) = run (eight 0) (2 :: List.replicate (t+3) 0) ∧
          (predict w (2 :: List.replicate (t+3) 0) = (fun _ => false) ∨
           predict w (2 :: List.replicate (t+3) 0) = (fun _ => true)) := by
        induction t with
        | zero => exact ⟨dark.trans (by decide +kernel),Or.inl dark⟩
        | succ t ih =>
          have stepAt (t : ℕ) : 2 :: List.replicate (t+1+3) (0 : Fin 3) =
              (2 :: List.replicate (t+3) 0) ++ [0] := by
            rw [show t+1+3 = (t+3)+1 by omega,List.replicate_add]
            rfl
          have p (u : List (Fin 3)) : predict w (u ++ [0]) =
              APFSib.EightMarks.step w false (predict w u) := by
            unfold predict
            rw [List.foldl_append]
            rfl
          have r (u : List (Fin 3)) : run (eight 0) (u ++ [0]) = op 0 (run (eight 0) u) := by
            unfold run
            rw [List.foldl_append]
            rfl
          rw [stepAt,p,r,← ih.1]
          rcases ih.2 with x|x
          · rw [x,lo]
            exact ⟨by decide +kernel,Or.inr rfl⟩
          · rw [x,hi]
            exact ⟨by decide +kernel,Or.inl rfl⟩
      exact (advance n).1
  · intro all
    apply (connection _ h s).1.mpr
    have r : predict w [2,0] = run (eight 0) [2,0] := all 1
    rw [r]
    decide +kernel

end Seeker.Source190
