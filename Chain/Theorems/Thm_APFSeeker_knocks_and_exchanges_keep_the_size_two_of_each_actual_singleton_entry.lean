/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_knocks_and_exchanges_keep_the_size_two_of_each_actual_singleton_entry
title: Every allowed tally run preserves the two individual squared lengths of the B06 family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Every allowed tally run preserves the two individual squared lengths of the B06 family. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_pair_supplies_a_nonzero_tally_and_each_finite_measurement_has_normalized_nonnegative_weights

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

theorem singleSize (s : Room) (j : Fin 2) :
    star (num s.2 j) * num s.2 j = (2 : GaussianInt) := by
  rw [parts]
  cases (context89 s.2 j).2 3 <;> cases (context89 s.2 j).2 7 <;> decide

theorem equalSize (s : Room) (r : List (RMove 2)) :
    ∀ j, star ((ractZ r *ᵥ num s.2) j) * ((ractZ r *ᵥ num s.2) j) = (2 : GaussianInt) := by
  induction r with
  | nil =>
    simp only [ractZ,one_mulVec]
    exact singleSize s
  | cons m r ih =>
    intro j
    rw [ractZ, ← mulVec_mulVec]
    cases m with
    | knock k =>
      have diag (d y : Fin 2 → GaussianInt) : (diagonal d *ᵥ y) j = d j * y j := by
        simp [mulVec,dotProduct,diagonal_apply]
      rw [rmatZ,diag]
      by_cases e : j = k
      · subst j
        rw [Function.update_self]
        have unit : star (⟨0,1⟩ : GaussianInt) * ⟨0,1⟩ = 1 := by decide
        rw [star_mul,mul_assoc,← mul_assoc (star (⟨0,1⟩ : GaussianInt)),unit,one_mul]
        exact ih k
      · simpa only [Function.update_of_ne e,Pi.one_apply,one_mul] using ih j
    | exch σ =>
      simpa [rmatZ,mulVec,dotProduct] using ih (σ j)

end Seeker.Prediction312
