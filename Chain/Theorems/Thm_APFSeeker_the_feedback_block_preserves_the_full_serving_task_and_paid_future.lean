/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_feedback_block_preserves_the_full_serving_task_and_paid_future
title: The feedback block preserves the full serving task and paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The feedback block preserves the full serving task and paid future. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_compensated_knock_advances_just_the_unaligned_headings

set_option autoImplicit false

namespace Seeker.Home293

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem cost : charge preword ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators compensate)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Dispatch.wireCost compensate

theorem prePaid (h : served C hr b w s a) :
    Complete C hr b (w.append preword) (prestate s) ∧
    (∀ i, value ((prestate s).2.1 i) = true) := by
  have ex : Executes step preword s (prestate s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have lit : ∀ i, value ((prestate s).2.1 i) = true := by
    rw [(untargeted s).1]
    exact h.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 ex cost
    (Series150.keepsTask C hr s _ rfl lit h.1.2.2.1),lit⟩

theorem paid (h : served C hr b w s a) :
    served C hr b (block w) (result s) (a.1,advance a.2) ∧
    (result s).1 = s.1 ∧ context89 (result s).2 0 = context89 s.2 0 := by
  obtain ⟨p,d⟩ := prePaid h
  refine ⟨⟨addRun C hr b _ _ _ _ p (Knock132.nativeRuns 1 _) (Knock132.nativeCost 1)
    (Knock132.keepTask C hr 1 _ d p.2.2.1),?_,action h.2.2⟩,rfl,
    (keepOther _ 0 1 (by decide)).trans (untargeted s).2.1⟩
  unfold result
  rw [Prepare150.ownAfter]
  exact d

end Seeker.Home293
