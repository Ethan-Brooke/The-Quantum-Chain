/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_same_original_trial_checks_each_successive_answer_with_a_moving_companion
title: The same original trial checks each successive answer with a moving companion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The same original trial checks each successive answer with a moving companion. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_product_takes_the_same_step_for_either_ring_but_the_matrix_separates_them
import Theorems.Thm_APFSeeker_a_candidate_trace_is_admitted_exactly_when_all_the_positive_offers_match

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

theorem matching (h : served C hr b w s a) (m : ℕ) (ks : List Bool) :
    served C hr b (play m w (ks.zip (report a ks))) (endAt m s ks) (advanceBy a ks) := by
  have e := (completeTrace h m (ks.zip (report a ks))).2
  have e1 : (ks.zip (report a ks)).map Prod.fst = ks := by
    rw [List.map_fst_zip]
    simp [size]
  have e2 : (ks.zip (report a ks)).map Prod.snd = report a ks := by
    rw [List.map_snd_zip]
    simp [size]
  rw [e1,e2] at e
  exact e rfl

theorem namedSeries (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ i : Fin 4, ∀ b : Bool,
      HeldGrid138.OriginalRun C hr b 0 ∧
      let w := Home293.inspect (Home293.again (startLeg 0 0) 3)
      let s := Home293.reached home 3
      served C hr b w s (i,3) ∧
      (∀ (m : ℕ) (ps : List (Bool × Bool)),
        ready C b (play m w ps) ↔ ps.map Prod.snd = report (i,3) (ps.map Prod.fst)) ∧
      ∀ (m : ℕ) (ks : List Bool),
        served C hr b (play m w (ks.zip (report (i,3) ks))) (endAt m s ks) (advanceBy (i,3) ks) ∧
        recover (i,3) (report (i,3) ks) = ks := by
  obtain ⟨a,d⟩ := originalPair C hc hr
  refine ⟨a.1,fun b => ?_⟩
  obtain ⟨r,h⟩ := d b
  have e := (Home293.calibrated h).2.1
  exact ⟨r,e,fun m ps => (completeTrace e m ps).1,
    fun m ks => ⟨matching e m ks,readBack _ _⟩⟩

end Seeker.Track294
