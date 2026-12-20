/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_old_key_feasibility_condition_is_equivalent_to_the_complete_unit_fragment_law
title: On any paid receiver history native support for the reference questions is necessary and sufficient for the full weights among short normalized laws
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: On any paid receiver history native support for the reference questions is necessary and sufficient for the full weights among short normalized laws. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_unit_fragment_reads_the_receiver_history_and_its_positive_screen_is_the_fixed_native_test
import Theorems.Thm_APFSeeker_the_relative_direction_detector_preserves_the_whole_task_and_returns_the_three_key_receipt

set_option autoImplicit false

namespace Seeker.Odds313
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}

theorem native (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room) :
    remaining C x w ⟨gTwo,detector (patternOf r)⟩ ↔ 0 < chance s (screen r) :=
  (paidTest hc p _).2.2.1.trans (lit r s).symm

theorem excluded (hc : 1 ≤ C) (p : paid C hr x w s) :
    ¬ ∃ y, Executes step (detector (patternOf s)) s y := by
  apply (paidTest hc p _).2.2.2.2
  rw [native hc p,← halved]
  exact not_lt.mpr (le_of_eq (compatible (received s)).2)

theorem calibrated (hc : 1 ≤ C) (p : paid C hr x w s)
    {W : Mx 2 → ℝ} (h : small W) :
    possible C x w W ↔ ∀ e : OccEf 2, W e.1 = (occupantFragment 2).weight (received s) e := by
  constructor
  · intro only
    apply (criterion (by decide) h (received s)).mp
    have low := (binary (by decide) h (flipValid (rayData (received s)).2.2.1)).1
    apply le_antisymm _ low
    by_contra! pos
    exact excluded hc p ((executes s _).mpr ((paidTest hc p _).2.2.1.mp (only s pos)))
  · intro all r pos
    obtain ⟨e,he⟩ := actualScreen r
    have same := (all e).trans (identifies s e)
    rw [he] at same
    exact (native hc p r).mpr (same ▸ pos)

theorem uniqueReading (hc : 1 ≤ C) (p : paid C hr x w s) :
    small (chance s) ∧ possible C x w (chance s) ∧
    ∀ W : Mx 2 → ℝ, small W → possible C x w W →
      ∀ m : OccMs 2, (∀ i, W (m.2.1 i).1 = chance s (m.2.1 i).1) ∧
      (∀ i, 0 ≤ W (m.2.1 i).1) ∧ ∑ i, W (m.2.1 i).1 = 1 := by
  have rep : ∀ A, chance s A = state (received s).1 A := fun A => (halved s A).symm
  refine ⟨?_,fun r => (native hc p r).mpr,?_⟩
  · intro m _
    simp only [rep]
    exact measured (received s) m
  · intro W h ok m
    have all := (calibrated hc p h).mp ok
    have dark := (criterion (by decide) h (received s)).mpr all
    obtain ⟨eq,rest⟩ := everyOutcome (by decide) h (received s) dark m
    exact ⟨fun i => (eq i).trans (identifies s _),rest⟩

end Seeker.Odds313
