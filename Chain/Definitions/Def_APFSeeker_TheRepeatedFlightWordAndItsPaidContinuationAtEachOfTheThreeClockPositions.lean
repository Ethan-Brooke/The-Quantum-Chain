/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_TheRepeatedFlightWordAndItsPaidContinuationAtEachOfTheThreeClockPositions
title: The repeated flight word and its paid continuation at each of the three clock positions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The repeated flight word and its paid continuation at each of the three clock positions. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_DepthAndMarksOnTheSamePaidFlight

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

open Seeker.Own281 (Move turns spell run stepRoom runGrid runPaid)

/-- At each repetition fly the specified number of laps and then run the same ring word. -/
def repeatWord (t : List Move) (r : ℕ) : ℕ → LocalWord
  | 0 => .nil _
  | k+1 => ((repeatWord t r k).append (laps101 r)).append (spell t)

open Seeker.TickOrbit101 (Offset clock pre tail placed)
open Seeker.Lineage091 (flightWord91)

/-- Use the actual histories at each clock value. Every offered suffix
starts at that value and pays for the entire history beginning at launch. -/
def atClock (C : NNReal) (b : Bool) (w : LocalWord) (n : ℕ) (o : Offset) :
    WordFrom Fr (clock o) → Prop := fun u =>
  InClass C gTwo (launch b) ⟨u.1, (w.append (laps101 n)).append ((pre o).append u.2)⟩

def finishLap : (o : Offset) → Word Fr (clock o) gTwo
  | .first => flightWord91
  | .second => tail .first
  | .third => tail .second

end Seeker.Flight290
