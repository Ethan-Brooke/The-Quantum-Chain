/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_TheReceiverDirectionAndItsFixedTwoRingQuestion
title: The normalized receiver and a fixed Boolean test for departure from a specified relative sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The normalized receiver and a fixed Boolean test for departure from a specified relative sign. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThePreparedRayAndANormalizedAssignmentOnAtMostThreeOutcomes
import Theorems.Thm_APFSeeker_one_original_launch_distinguishes_two_jointly_equal_turns_and_then_fixes_all_probabilities_after_storage
import Theorems.Thm_APFSeeker_any_two_distinct_two_ring_probability_tables_have_a_paid_witness_among_four_original_cell_tests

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

abbrev Pattern := Signs × Signs

def patternOf (s : Room) : Pattern := (signAt s 0,signAt s 1)

def component (a : Signs) : GaussianInt := ⟨signZ a.1,signZ a.2⟩

/-- Comparison by cross multiplication. No probability table enters the wire. -/
def differs (u z : Pattern) : Bool :=
  decide (component u.1 * component z.2 ≠ component u.2 * component z.1)

def question (u : Pattern) : Expr :=
  let atD := fun a b c => selectE (.var 19) (literal (differs u ((a,b),(c,true))))
      (literal (differs u ((a,b),(c,false))))
  let atC := fun a b => selectE (.var 15) (atD a b true) (atD a b false)
  let atB := fun a => selectE (.var 10) (atC a true) (atC a false)
  selectE (.var 6) (atB true) (atB false)

def detectorWire (u : Pattern) : Wire twoModulators.dims :=
  (fun _ => question u, fun j => .var (2+j.val))

def detector (u : Pattern) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (detectorWire u)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def detected (u : Pattern) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims (detectorWire u) s.2)

noncomputable def unitPair (s : Room) : Fin 2 → ℂ :=
  (1/2 : ℝ) • toCN (num s.2)

end Seeker.Odds313
