/-
name: APFSeeker_S318_TheEndingsAfterTheCopyAndTheirRawJoints
title: The endings after the copy, and their raw joints
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 318 of the packet 350 to 353 (251 sources), Closet seeker/318/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 318, each under the author's own name and, where there is one, the author's own comment: Void318.out,
    Void318.traceWord, Void318.rawOf, Void318.tested.
 Sources, in order: SeekerVoid318.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316

namespace Seeker.Void318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

def out (s : Room) (i : Ending) := coarseRoom (finish s i)

def traceWord (w : Offer) (s : Room) (i : Ending) :=
  (Astra.RecordRefinement316.history (afterB w s) s i).append coarseWord

def rawOf (a b : Signs) : JointM :=
  pairM ⟨APFMark.Inside.signZ a.1,APFMark.Inside.signZ a.2⟩
    ⟨APFMark.Inside.signZ b.1,APFMark.Inside.signZ b.2⟩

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

/-- The same original coarse readout on the two *single* knocks.
    One of its two already paid cells separates them at every held input. -/
def tested (w : Offer) (i : Fin 2) := (w.append (nativeWord i)).append coarseWord

end Seeker.Void318
