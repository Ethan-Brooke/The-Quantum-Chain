/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_original_pair_supplies_a_nonzero_tally_and_each_finite_measurement_has_normalized_nonnegative_weights
title: The two actual ring outputs give a nonzero number and normalized measurement weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The two actual ring outputs give a nonzero number and normalized measurement weights. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_history_predictor_fixes_the_two_original_ring_contexts_after_every_common_paid_return
import Definitions.Def_APFSib_TheTalliesFragmentOnNRingsItsStatesNonzeroGaussianNumbersItsEffectsGaussianMapsReadBetweenNoughtAndTheSizeItsWeightTheRatioReadingAndItsRuns

set_option autoImplicit false

namespace Seeker.Prediction312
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

theorem nonzero (s : Room) : num s.2 ≠ 0 := by
  intro h
  have e := congrArg (fun v : Fin 2 → GaussianInt => (v 0).re) h
  change (num s.2 0).re = 0 at e
  rw [parts] at e
  cases r : (context89 s.2 0).2 3 <;> simp [r,APFMark.Inside.signZ] at e

/-- Includes all of Sib's finite tally measurements. -/
theorem normalized {n : ℕ} (x : TalSt n) (M : TalMs n) :
    (∀ i, 0 ≤ (tallyFragment n).weight x (M.2.1 i) ∧
      (tallyFragment n).weight x (M.2.1 i) ≤ 1) ∧
    ∑ i : Fin M.1, (tallyFragment n).weight x (M.2.1 i) = 1 := by
  have h0 : 0 ≤ sizeZ x.1 := by
    rw [sizeZ_eq]
    exact Finset.sum_nonneg fun j _ => GaussianInt.norm_nonneg _
  have pos : 0 < (sizeZ x.1 : ℚ) := by
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm (mt (sizeZ_eq_zero _).mp x.2))
  constructor
  · intro i
    obtain ⟨l,r⟩ := (M.2.1 i).2.2 x.1
    have h : 0 ≤ readQ x.1 (M.2.1 i).1 ∧ readQ x.1 (M.2.1 i).1 ≤ 1 := by
      unfold readQ
      refine ⟨div_nonneg (by exact_mod_cast l) pos.le,(div_le_one pos).mpr ?_⟩
      exact_mod_cast r
    change 0 ≤ (readQ x.1 (M.2.1 i).1 : ℝ) ∧ (readQ x.1 (M.2.1 i).1 : ℝ) ≤ 1
    exact_mod_cast h
  · have h : ∑ i : Fin M.1, readQ x.1 (M.2.1 i).1 = 1 := by
      unfold readQ
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul,← div_eq_mul_inv,← Int.cast_sum,← readZ_sum x.1 Finset.univ (fun i => (M.2.1 i).1),M.2.2]
      exact the_unit_reads_every_number_as_one x.1 x.2
    change ∑ i : Fin M.1, (readQ x.1 (M.2.1 i).1 : ℝ) = 1
    exact_mod_cast h

end Seeker.Prediction312
