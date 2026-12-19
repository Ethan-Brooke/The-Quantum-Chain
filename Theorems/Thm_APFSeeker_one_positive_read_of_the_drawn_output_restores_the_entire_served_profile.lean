/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_one_positive_read_of_the_drawn_output_restores_the_entire_served_profile
title: One positive read of the drawn output restores the entire served profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: One positive read of the drawn output restores the entire served profile. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sign_of_the_rank_one_entry_swaps_between_the_two_possible_next_knocks
import Theorems.Thm_APFSeeker_the_two_native_outputs_announce_complementary_answers_on_held_marks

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

theorem sample (h : served C hr b w s a) (t : Bool) :
    Complete C hr b (w.append sense) (shown s) ∧
    (ready C b (ask w t) ↔ t = bit a) ∧
    (t = bit a → Complete C hr b (ask w t) (shown s)) ∧
    charge (ask w t) = keys := by
  have ex : Executes step sense s (shown s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have lit : ∀ i, value ((shown s).2.1 i) = true := by
    rw [(unaltered s).1]
    exact h.2.1
  have q := addRun C hr b _ _ _ _ h.1 ex cost
    (Series150.keepsTask C hr s _ rfl lit h.1.2.2.1)
  have d := Cells151.completeRead C hr b _ _ q (port t)
  rw [portIff h.2.2] at d
  exact ⟨q,d⟩

theorem probe (h : served C hr b w s a) (t : Bool) :
    (ready C b (checked w t) ↔ t = bit a) ∧
    (t = bit a → served C hr b (checked w t) (finish s) a ∧
      Withdraw191.joined C hr b w (checked w t) s (finish s)) := by
  have q := sample h t
  have ok (e : t = bit a) : served C hr b (checked w t) (finish s) a := by
    have r := appendPulse (q.2.2.1 e) (by rw [(unaltered s).1]; exact h.2.1) true
    rw [(unaltered s).2] at r
    exact ⟨r,(Reference292.total h).2.1.2⟩
  exact ⟨⟨fun e => q.2.1.mp (before (pulse true) q.2.2.2 e),
    fun e => (ok e).1.2.1⟩,fun e => ⟨ok e,coincide h (ok e) rfl⟩⟩

theorem markTestsMatrix (h : served C hr b w s a) :
    (ready C b (checked w true) ↔
      (matrixOf (asOne s) 0 1).re < (matrixOf (asOne s) 0 1).im) ∧
    (ready C b (checked w false) ↔ ¬ready C b (checked w true)) := by
  rw [(probe h true).1,(probe h false).1,← matrixSign h.2.2]
  cases bit a <;> decide

end Seeker.Track294
