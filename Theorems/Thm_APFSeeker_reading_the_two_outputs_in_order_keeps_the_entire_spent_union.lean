/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_reading_the_two_outputs_in_order_keeps_the_entire_spent_union
title: Reading the two outputs in order keeps the entire spent union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: Reading the two outputs in order keeps the entire spent union. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_contact_computes_both_relative_openings_from_the_four_signs

set_option autoImplicit false

namespace Seeker.Reference292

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem pulseCost (r : Bool) : charge (pulse r) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (links r))) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (links r)

theorem appendPulse (h : Complete C hr b w s) (lit : ∀ i, value (s.2.1 i) = true) (r : Bool) :
    Complete C hr b (w.append (pulse r)) (put r s) := by
  have ex : Executes step (pulse r) s (put r s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have light : ∀ i, value ((put r s).2.1 i) = true := by
    rw [(preservesSigns s r).2.1]
    exact lit
  exact addRun C hr b w _ s _ h ex (pulseCost r)
    (Series150.keepsTask C hr s _ rfl light h.2.2.1)

theorem before (p : LocalWord) (h : charge w = keys)
    (ok : ready C b (w.append p)) : ready C b w := by
  obtain ⟨⟨z,e⟩,fit⟩ := ok
  obtain ⟨t,l,_⟩ := (executes_append step w p _ z).mp e
  refine ⟨⟨t,l⟩,?_⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  change calibration gTwo (charge (w.append p)) ≤ cap C gTwo at fit
  rw [charge_append] at fit
  rw [h] at fit ⊢
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_union_left))) fit

theorem stamp (h : served C hr b w s a) :
    Complete C hr b (w.append (pulse false)) (flags s) ∧
    (ready C b (checkA w) ↔ firstB a = true) ∧
    (firstB a = true → Complete C hr b (checkA w) (flags s)) ∧
    charge (checkA w) = keys := by
  have t := appendPulse h.1 h.2.1 false
  have r := Cells151.completeRead C hr b _ (flags s) t (site 0)
  rw [(outputs h.2.2).1] at r
  exact ⟨t,r⟩

theorem serial (h : served C hr b w s a) :
    (ready C b (checkAB w) ↔ firstB a = true ∧ secondB a = true) ∧
    (firstB a = true ∧ secondB a = true → Complete C hr b (checkAB w) (flags s)) := by
  have t := stamp h
  have second (u : firstB a = true) := Cells151.completeRead C hr b _ _ (t.2.2.1 u) (site 1)
  constructor
  · constructor
    · intro yes
      have u := t.2.1.mp (before _ t.2.2.2 yes)
      exact ⟨u,(outputs h.2.2).2.symm.trans ((second u).1.mp yes)⟩
    · exact fun ⟨u,v⟩ => (second u).1.mpr ((outputs h.2.2).2.trans v)
  · exact fun ⟨u,v⟩ => (second u).2.1 ((outputs h.2.2).2.trans v)

end Seeker.Reference292
