/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_selector_keeps_exactly_the_first_listed_record_and_serves_the_complete_family
title: The selector keeps exactly the first listed record and serves the complete family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The selector keeps exactly the first listed record and serves the complete family. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_output_selects_the_same_rearrangement_of_both_rings

set_option autoImplicit false

namespace Seeker.Fold296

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
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem sideOne (m : Memory) :
    sideAt twoModulators.dims twoModulators.content 1 (runWire twoModulators.dims wire m) =
      sideAt twoModulators.dims twoModulators.content 1 m := rfl

theorem price : charge send = {inrE gTwo 0} := by
  classical
  have e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators wire) = {0} := by
    rw [APFMark.Words.keptFrag]
    ext i
    fin_cases i
    · apply iff_of_true _ (by decide)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,by decide,?_⟩
      exact ⟨((fun _ => Form.blank),fun _ => Form.cross Form.blank),(show true ≠ false by decide)⟩
    · apply iff_of_false _ (by decide)
      intro hi
      obtain ⟨_,_,_,m,ne⟩ := Finset.mem_filter.mp hi
      exact ne (sideOne m)
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators wire)).map (inrE gTwo) ∪ ∅ = _
  rw [Finset.union_empty,e,Finset.map_singleton]

theorem paid (h : served C hr b w s a) :
    served C hr b (w.append send) (result s) (select a) := by
  have lit : ∀ i, value ((result s).2.1 i) = true := by
    intro i
    fin_cases i
    · rfl
    · exact h.2.1 1
  have small : charge send ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators wire)) ∪ ∅ ⊆ keys
    simpa only [Finset.union_empty] using Dispatch.wireCost wire
  have ex : Executes step send s (result s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  exact ⟨addRun C hr b _ _ _ _ h.1 ex small
    (Series150.keepsTask C hr s _ rfl lit h.1.2.2.1),lit,action h.2.2⟩

end Seeker.Fold296
