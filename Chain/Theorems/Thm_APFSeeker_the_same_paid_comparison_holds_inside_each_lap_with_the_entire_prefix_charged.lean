/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_same_paid_comparison_holds_inside_each_lap_with_the_entire_prefix_charged
title: The same paid comparison holds inside each lap with the entire prefix charged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The same paid comparison holds inside each lap with the entire prefix charged. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_on_the_actual_served_pair_a_flight_preserves_the_order_distinction_while_the_traveling_fields_agree
import Definitions.Def_APFSeeker_TheRepeatedFlightWordAndItsPaidContinuationAtEachOfTheThreeClockPositions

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

open Seeker.TickOrbit101 (Offset clock pre tail placed)
open Seeker.Lineage091 (flightWord91)

theorem closeLap (o : Offset) : (pre o).append (finishLap o) = flightWord91 := by
  cases o <;> rfl

theorem before (h : base C hr b w s a) (n : ℕ) (o : Offset) (u : WordFrom Fr (clock o)) :
    atClock C b w n o u ↔ image C s n ⟨u.1,(pre o).append u.2⟩ :=
  (reach h n).1.2.2.2.2.2 _

theorem after (h : base C hr b w s a) (n : ℕ) (o : Offset) (u : WordFrom Fr gTwo) :
    atClock C b w n o ⟨u.1,(finishLap o).append u.2⟩ ↔ image C s (n+1) u := by
  change InClass C gTwo (launch b)
    ⟨u.1,(w.append (laps101 n)).append ((pre o).append ((finishLap o).append u.2))⟩ ↔ _
  rw [← Word.append_assoc (pre o),closeLap,← Word.append_assoc,Word.append_assoc w]
  exact (reach h (n+1)).1.2.2.2.2.2 _

theorem eachTick (hc : 1 ≤ C) (h : base C hr b w s a) (k : base C hr b v z d)
    (n m : ℕ) (o : Offset) :
    atClock C b w n o = atClock C b v m o ↔ a = d ∧ sameDepth C n m := by
  rw [← completeIff hc h k n m]
  constructor
  · intro e
    apply (reflect hc h k n m 1).mp
    funext u
    exact propext ((after h n o u).symm.trans
      ((iff_of_eq (congrFun e _)).trans (after k m o u)))
  · intro e
    funext u
    exact propext ((before h n o u).trans
      ((iff_of_eq (congrFun e _)).trans (before k m o u).symm))

end Seeker.Flight290
