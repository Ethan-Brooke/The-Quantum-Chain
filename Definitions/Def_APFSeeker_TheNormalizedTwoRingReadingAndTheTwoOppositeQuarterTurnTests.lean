/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_TheNormalizedTwoRingReadingAndTheTwoOppositeQuarterTurnTests
title: The normalized two-ring reading and opposite quarter-turn tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The normalized two-ring reading and opposite quarter-turn tests. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_tally_measurements_after_any_common_paid_return_have_the_same_outcome_probabilities
import Theorems.Thm_APFSeeker_knocks_and_exchanges_keep_the_size_two_of_each_actual_singleton_entry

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
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

def table : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![1,⟨0,1⟩;⟨0,-1⟩,1]

/-- A projection in the complex layer. Its off-diagonal entries need halves. -/
noncomputable def phaseTest : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • table.map GaussianInt.toComplex

noncomputable def chance (s : Room) (E : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  state (toCN (num s.2)) E / state (toCN (num s.2)) 1

end Seeker.Prediction312
