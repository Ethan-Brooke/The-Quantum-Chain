/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_the_complete_check_word_executes_exactly_on_agreeing_answers
title: The complete check word executes exactly on agreeing answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: The complete check word executes exactly on agreeing answers. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_each_instruction_has_its_native_test_and_service_endpoint
import Theorems.Thm_APFSeeker_four_binary_checks_separate_all_pairs_and_the_last_move_restores_both_headings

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem agree (h : served C hr b w s a) (ks : List (Option Bool)) (d : Pair) :
    (ready C b (buildWord ks w d) ↔ answers ks d = answers ks a) ∧
    (answers ks d = answers ks a →
      served C hr b (buildWord ks w d) (run update ks s) (run motion ks a)) := by
  induction ks generalizing d a w s with
  | nil => exact ⟨iff_of_true h.1.2.1 rfl,fun _ => h⟩
  | cons k ks ih =>
    cases k with
    | some k => exact ih (movePaid h k d) (command k d)
    | none =>
      have q := Track294.probe h (Track294.bit d)
      have nextStep (e : Track294.bit d = Track294.bit a) := ih (q.2 e).1 d
      simp only [buildWord,offer,motion,answers,List.cons.injEq,run,update]
      refine ⟨⟨fun ok => ?_,fun e => (nextStep e.1).1.mpr e.2⟩,
        fun e => (nextStep e.1).2 e.2⟩
      have e := q.1.mp (early ok)
      exact ⟨e,(nextStep e).1.mp ok⟩

theorem answer (h : served C hr b w s a) (d : Pair) :
    ready C b (buildWord script w d) ↔ d = a :=
  (agree h script d).1.trans (unique a d)

theorem returns (h : served C hr b w s a) :
    served C hr b (buildWord script w a) (run update script s) a := by
  have z := (agree h script a).2 rfl
  rw [restored] at z
  exact z

end Seeker.Switch295
