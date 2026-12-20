/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_TheUnitStateOfAReachedPairAndTheOldKeySupportCondition
title: The unit state of a receiver history and the operational condition on four relative directions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The unit state of a receiver history and the operational condition on four relative directions. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_unit_number_of_the_reached_receiver_reads_exactly_the_normalized_score
import Theorems.Thm_APFSeeker_the_relative_sign_wire_tests_the_two_cross_products_using_only_the_original_keys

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

noncomputable def received (s : Room) : OccSt 2 := ⟨unitPair s,sizeOne s⟩

noncomputable def screen (r : Room) : Mx 2 := 1 - ray (received r)

/-- The question is fixed by the reference signs alone. Positive weight
requires the actual charged word to be possible. No numerical weight is given. -/
def possible (C : NNReal) (x : Room) (w : Word Fr gTwo gTwo) (W : Mx 2 → ℝ) : Prop :=
  ∀ r : Room, 0 < W (screen r) → remaining C x w ⟨gTwo,detector (patternOf r)⟩

end Seeker.Odds313
