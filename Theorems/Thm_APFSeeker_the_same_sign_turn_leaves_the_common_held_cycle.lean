/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_same_sign_turn_leaves_the_common_held_cycle
title: Two drawings agree on ordinary knocks and diverge after the same turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Rows 770 and 1539 with the full ordinary comparison from 184 and the unchanged turn of 188.
statement: The same turn updates the visible positions in order. It leaves the held orbit. The responses at every third and subsequent odd low tick after this intervention differ.
-/
import Theorems.Thm_APFSeeker_what_the_reentering_mark_determines_before_the_ring_is_chosen
import Theorems.Thm_APFSeeker_the_two_reading_counts_differ_at_the_same_price_and_cut

set_option autoImplicit false

namespace Seeker.Sign189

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


theorem phases (c : Fin 4) : eight c = Wide184.held (c+2) := by
  fin_cases c <;> decide +kernel

theorem normal (c : Fin 4) (t : ℕ) :
    APFSib.EightMarks.run Wide184.wide (APFSib.EightMarks.inputAt (c+1)) (eight c) t =
    APFSib.EightMarks.run APFSib.EightMarks.e4Net
      (APFSib.EightMarks.inputAt (c+1)) (eight c) t := by
  have bit : APFSib.EightMarks.inputAt (c+1) =
      APFSib.EightMarks.inputAt ((c+2)+1) := by fin_cases c <;> decide +kernel
  rw [phases c,bit]
  exact Wide184.sameRun _ _

theorem sameTurn (s : Room) :
    word 2 = Origin188.command 2 ∧
    (let y := (context89 (act turn s).2 0).2
     let x := (context89 s.2 0).2
     (y 3,y 7) = APFPaper5.K2.RunOfKnocks.knock (x 3,x 7)) := by
  refine ⟨rfl,?_⟩
  rw [Origin188.turnFirst]
  rfl

theorem outside (c : Fin 4) : ∀ d : Fin 4, op 2 (eight c) ≠ eight d := by
  obtain ⟨_,hB,hQ,_,σ,_,move⟩ := Wide184.tests
  intro d
  rw [phases c,phases d]
  apply noIsolatedHold _ _ _ hB hQ σ move (c+2)
  · intro i h g
    simp [op,h,g]
  · fin_cases c <;> decide +kernel

theorem repeated (k : ℕ) :
    run (run (eight 0) [2]) ([0,0,0] ++ List.replicate (2*k) 0) = (fun _ => false) ∧
    travel (travel (eight 0) [2]) ([0,0,0] ++ List.replicate (2*k) 0) = eight 0 := by
  have a (x : Gates) (u v : List (Fin 3)) : run x (u ++ v) = run (run x u) v := by
    simp only [run,List.foldl_append]
  have d (x : Gates) (u v : List (Fin 3)) :
      travel x (u ++ v) = travel (travel x u) v := by
    simp only [travel,List.foldl_append]
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ,List.replicate_add,← List.append_assoc,a,d,ih.1,ih.2]
    decide +kernel

end Seeker.Sign189
