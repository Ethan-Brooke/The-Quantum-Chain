/-
name: APFSeeker_S332_TheLatchedSampleOfTheSourceAndItsRelay
title: The latched sample of the source, and its relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 332 of the packet 350 to 353 (251 sources), Closet seeker/332/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 332, each under the author's own name and, where there is one, the author's own comment: Latch332.flip,
    Latch332.put, Latch332.armed, Latch332.localTurn, Latch332.want, Latch332.write, Latch332.save, Relay332.testE, Relay332.link,
    Relay332.pushAt, Relay332.send.
 Sources, in order: Latch332, Relay332.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Impulse330
end Seeker.Impulse330
namespace Seeker.Latch332
end Seeker.Latch332
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Port331
end Seeker.Port331
namespace Seeker.Pulse330
end Seeker.Pulse330
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Sense331
end Seeker.Sense331

namespace Seeker.Latch332
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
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
variable {y : Room}
open Motion330 Impulse330 Pulse330 Sense331
open Interface149 (Phase eightHeld)

/-- The two added contacts act on the existing Boolean cells only. -/
def flip (b a : Bool) := b != a

def put (b : Bool) (z : Bank) : Bank :=
  fun i => if i.val = 0 then flip b (z 0) else z i

def armed (r : Raw) := (r.1 != r.2 0) == r.2 4

def localTurn (r : Raw) : Raw := (flip (armed r) r.1,put (armed r) r.2)

def want (u : Signs) := !(u.1 != u.2)

def write (u : Signs) (r : Raw) : Raw := (r.1,put (r.1 != want u) r.2)

def save (r : Raw) : Raw := (r.1,put true r.2)

end Seeker.Latch332

namespace Seeker.Relay332
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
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
variable {y : Room}
open Native331 Latch332 Port331 Motion330
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Return304 (oneWire push instruction runOne)
open Fiber220 (toggle)

/-- Local decoder on drive, gate zero and gate four.
    The other wire sees only the drive and the two remote signs. -/
def testE (sample : Bool) : Expr :=
  if sample then toggle (.var 2) (.cross (toggle (.var 15) (.var 19)))
  else .cross (toggle (toggle (.var 2) (.var 3)) (.var 7))

def link (sample : Bool) : Wire twoModulators.dims :=
  (fun j => .var j.val, fun j =>
     if j.val = 0 ∧ sample = false then toggle (testE sample) (.var 2)
     else if j.val = 1 then toggle (testE sample) (.var 3)
     else .var (2+j.val))

def pushAt (k : Bool) (s : Room) := push (link k) s

def send (k : Bool) := instruction (link k)

end Seeker.Relay332
