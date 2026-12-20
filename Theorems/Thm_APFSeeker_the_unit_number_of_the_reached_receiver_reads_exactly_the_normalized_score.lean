/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_unit_number_of_the_reached_receiver_reads_exactly_the_normalized_score
title: The reached B06 pair supplies an actual unit number with every original effect weight equal to the normalized K2 reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The reached B06 pair supplies an actual unit number with every original effect weight equal to the normalized K2 reading. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReceiverDirectionAndItsFixedTwoRingQuestion
import Theorems.Thm_APFSeeker_one_excluded_outcome_fixes_all_weights_of_all_measurements_on_the_original_fragment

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

theorem halved (s : Room) (A : Mx 2) :
    state (unitPair s) A = chance s A := by
  let v := toCN (num s.2)
  rw [chance,mass]
  change (star ((1/2 : ℝ) • v) ⬝ᵥ (A *ᵥ ((1/2 : ℝ) • v))).re =
    (star v ⬝ᵥ (A *ᵥ v)).re / 4
  rw [star_smul,star_trivial,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem sizeOne (s : Room) : state (unitPair s) 1 = 1 := by
  rw [halved,chance,mass]
  norm_num

theorem element (s : Room) (j : Fin 2) :
    unitPair s j = GaussianInt.toComplex (component (signAt s j)) / 2 := by
  change (1/2 : ℝ) • GaussianInt.toComplex (num s.2 j) = _
  have a : num s.2 j = component (signAt s j) := parts s.2 j
  rw [a,Complex.real_smul]
  push_cast
  ring

end Seeker.Odds313
