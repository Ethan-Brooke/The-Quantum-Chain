/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_TheTwoPhaseSumAndTheOffDiagonalEntryOfTheOneWayReading
title: The two phase sum and the off diagonal entry of the one way reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: The two phase sum and the off diagonal entry of the one way reading. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToPresentTheServedRingsAndTheQuestionAtTheDestination

set_option autoImplicit false

namespace Seeker.Destination291

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Way278 (Distinction)
open APFPaper6.TurnRule3 (V3 Num4)
open APFTwoG (NumG)
open APFTwoG.TwoWays (Joint2 pairOf quarter jquarter)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open APFTwoG.Place (cpart)
open APFSib.TwentyNovember (countAt ticks)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}
/-- The entry at (0,1) written as two integers. -/
def crossEntry (a : Pair) : ℤ × ℤ :=
  let q := vector a
  (q.r * q.y + q.x * q.z, q.x * q.y - q.r * q.z)

/-- Give the observer the whole phase sum, even when the chosen factors
might not separate all sums. -/
def total (a : Pair) : Fin 4 := a.1 + a.2

/-- A nonzero instance, on a single chosen heading in each factor. -/
def embedding (i : Fin 4) : NumG :=
  let q := vector (i,0)
  ⟨q.r,q.x,0,0⟩

def top (a : Pair) : ℤ × ℤ :=
  let j := separate embedding embedding a
  (j.1.r,j.1.x)

end Seeker.Destination291
