/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_a_single_paid_history_reads_the_two_twin_columns_and_their_common_reverse_quarter_turn
title: The two reached cuts read opposite columns and the sixth frame gives the reverse quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: The two reached cuts read opposite columns and the sixth frame gives the reverse quarter turn. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_four_frame_steps_execute_the_twin_on_every_held_mark_of_both_original_rings
import Definitions.Def_APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

open APFSib.Undoing (frame)

theorem firstNonzero (s : Room) : asSpinor (reading s) 0 ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [asSpinor, reading, APFMark.Inside.numOfTwo, APFMark.Inside.signZ] at e
  split at e <;> split at e <;> norm_num at e

theorem fourth (q : Num4) : asSpinor (frame^[4] q) = -asSpinor q := by
  funext j
  fin_cases j <;> simp [asSpinor, Function.iterate_succ_apply, frame] <;> ring

theorem sixth (q : Num4) :
    asSpinor (frame^[6] q) = (-Complex.I) • asSpinor q := by
  funext j
  fin_cases j <;> simp [asSpinor, Function.iterate_succ_apply, frame]
  · linear_combination (q.x : ℂ) * Complex.I_sq
  · linear_combination (q.z : ℂ) * Complex.I_sq

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem link (h : served C hr b w s a) :
    cuts s = twin (asSpinor (reading s)) := by
  unfold cuts twin
  rw [(frameRun h 4).2.2.2,fourth]

theorem phaseWitness (h : served C hr b w s a) :
    cuts (mirror^[6] s) = (-Complex.I) • cuts s := by
  rw [link (frameRun h 6).1,link h,(frameRun h 6).2.2.2,sixth]
  funext j
  cases j <;> simp [twin,split]

end Seeker.Mass206
