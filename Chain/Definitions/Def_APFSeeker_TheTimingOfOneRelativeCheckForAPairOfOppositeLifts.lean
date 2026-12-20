/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_TheTimingOfOneRelativeCheckForAPairOfOppositeLifts
title: Which of the two checks to use when the product and matrix have been supplied
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Which of the two checks to use when the product and matrix have been supplied. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_common_schedule_resolves_the_pair_and_recovers_the_original_profile

set_option autoImplicit false

namespace Seeker.Switch295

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
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

/-- Switch first, sample on either side of one first-ring knock, then undo the changes. -/
def one : Bool → List (Option Bool)
  | false => [some false,none,some false]
  | true => [some false,some true,none,some true,some true,some true,some false]

def two : List (Option Bool) :=
  [some false,none,some true,none,some true,some true,some true,some false]

def timing (x : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  decide (x.1.1 = -x.2.2 ∧ x.1.2 = x.2.1)

end Seeker.Switch295
