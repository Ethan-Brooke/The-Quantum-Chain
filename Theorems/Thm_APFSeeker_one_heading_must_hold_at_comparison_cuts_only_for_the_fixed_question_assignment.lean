/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_one_heading_must_hold_at_comparison_cuts_only_for_the_fixed_question_assignment
title: One heading must hold at comparison cuts only for the fixed question assignment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: One heading must hold at comparison cuts only for the fixed question assignment. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_positive_read_of_the_drawn_output_restores_the_entire_served_profile
import Theorems.Thm_APFSeeker_the_original_word_pays_for_each_choice_and_the_common_flight

set_option autoImplicit false

namespace Seeker.Track294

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem singlePositive (h : served C hr b w s a) :
    ready C b (checked w true) ↔ ready C b (runBoth w) := by
  rw [(probe h true).1,(finalIff h).1,bit]
  cases firstB a <;> cases secondB a <;> decide

theorem fixedAtCut (h : served C hr b w s a) :
    (∀ n : ℕ, n < 4 →
      (ready C b (checked (walk w n) true) ↔ allowed C b (walk w n))) ↔ a.2 = 3 := by
  rw [← Home293.fitIff h]
  unfold fits
  apply forall_congr'
  intro n
  rw [singlePositive (Home293.tour h n).1]

theorem leaveAndReturn {i : Fin 4} (h : served C hr b w s (i,3)) :
    let v := w.append (nativeWord 1)
    let u := (twiceWord v false).append (nativeWord 1)
    served C hr b v (after 1 s) (i,0) ∧ ¬fits C b v ∧
    served C hr b u (after 1 (twiceRoom (after 1 s) false)) (i,3) ∧ fits C b u ∧
    Withdraw191.joined C hr b w u s (after 1 (twiceRoom (after 1 s) false)) := by
  have t := secondPaid h
  have e := secondPaid (twicePaid t false)
  exact ⟨t,fun f => (by decide : (0 : Fin 4) ≠ 3) ((Home293.fitIff t).mp f),
    e,(Home293.fitIff e).mpr rfl,coincide h e rfl⟩

end Seeker.Track294
