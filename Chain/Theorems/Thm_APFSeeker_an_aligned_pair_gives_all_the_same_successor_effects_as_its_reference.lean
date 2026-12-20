/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_an_aligned_pair_gives_all_the_same_successor_effects_as_its_reference
title: Relative alignment alone fixes every successor reading of the two ring fragment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Relative alignment alone fixes every successor reading of the two ring fragment. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ACopyAndKnocksAfterAReceiverTest

set_option autoImplicit false

namespace Seeker.Serial315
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

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem timesUnit (n : ℕ) (a : Signs) :
    component (rotate n a) = (⟨0,1⟩ : GaussianInt)^n * component a := by
  have e : ∀ b : Signs, component (spin b) = (⟨0,1⟩ : GaussianInt) * component b := by
    decide
  induction n with
  | zero => rw [rotate,pow_zero,one_mul]
  | succ n ih => rw [rotate,e,ih,pow_succ',mul_assoc]

theorem alignedDark {n : ℕ} (a : alignedAt n y) (b : alignedAt n s) :
    chance y (screen s) = 0 := by
  rw [determinant]
  have e : component (patternOf s).1 * component (patternOf y).2 =
      component (patternOf s).2 * component (patternOf y).1 := by
    change component (signAt s 0) * component (signAt y 1) =
      component (signAt s 1) * component (signAt y 0)
    rw [a,b,timesUnit,timesUnit]
    ac_rfl
  rw [e,sub_self,zero_div,Complex.normSq_zero]

theorem alignedRead {n : ℕ} (hc : 1 ≤ C) (p : paid C hr x w y)
    (a : alignedAt n y) (b : alignedAt n s) {A : Mx 2} (e : valid A) :
    chance y A = chance s A :=
  (fixed (by decide) (uniqueReading hc p).1 (received s) (alignedDark a b) e).trans (halved s A)

end Seeker.Serial315
