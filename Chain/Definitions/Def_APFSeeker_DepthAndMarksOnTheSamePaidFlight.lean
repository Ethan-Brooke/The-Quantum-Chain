/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_DepthAndMarksOnTheSamePaidFlight
title: The depth question keeps the spent prefix at the same original receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The depth question keeps the spent prefix at the same original receiver. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_paid_receiver_can_use_a_motion_reading_and_return_with_only_a_raw_trace

set_option autoImplicit false

namespace Seeker.Flight290

open LawsOfForm APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Contact (Memory)
open Seeker.Cells151 (residual residualIff)
open Seeker.Frame194
open Seeker.Reuse116
open Seeker.Radius102 (distinguish102 probeKey test elapsed)
open Seeker.Lineage092 (served92)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w v : LocalWord} {s z : Room}
variable {a d : Pair}

/-- Equality of the observations of depth that fit the spent prefix. -/
def sameDepth (C : NNReal) (n m : ℕ) : Prop :=
  n = m ∨ (cap C gTwo < 4 ∧ n % 2 = m % 2)

/-- The complete paid comparison at aligned cuts. -/
def image (C : NNReal) (s : Room) (n : ℕ) := residual C (room101 n s)

/-- A calibrated prefix may set the held rings while retaining the original traveling grid and book. -/
def base (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room) (a : Pair) : Prop :=
  served C hr b w s a ∧ s.1 = home.1

end Seeker.Flight290
