/-
name: APFSeeker_S329_TheReceiversOfPeriodFourTheirLastTwoFlagsAndTheRivals
title: The receivers of period four, their last two flags, and the rivals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 329 of the packet 350 to 353 (251 sources), Closet seeker/329/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 329, each under the author's own name and, where there is one, the author's own comment: Relay329.restore,
    Order329.stepAt, Order329.idle, Order329.lamp, Order329.short, Hand329.backward, Depth329.needs, Depth329.half, Depth329.reverses,
    Panel329.side, Panel329.front, Panel329.exposed, Panel329.insert, Gate329.gate, Gate329.result, Gate329.connect, Run329.state,
    Run329.present, Run329.prepared, Run329.script, Run329.room, Run329.sourceWord, Run329.sourceRoom, Run329.flag, Run329.mid,
    Any329.read, Any329.gate, Any329.outRoom, Any329.connect, Any329.chain, Any329.script, Any329.room, Rival329.detour, Rival329.code,
    Sum329.follows, Sum329.keepsIdle, Visits329.rounds, Visits329.Visit, Visits329.idx, Visits329.past, Visits329.atVisit, Visits329.front,
    Visits329.reaches, Visits329.bare, Visits329.endWord, Reverse329.reverseTurn, Reverse329.script, Reverse329.room,
    Reverse329.otherNumber, Check329.refWord, Check329.refRoom, Check329.bare, Criterion329.gap, Criterion329.atVisits, Memory329.works,
    Result329.trial.
 Sources, in order: Relay329, Order329, Hand329, Depth329, Panel329, Gate329, Run329, Any329, Rival329, Sum329, Visits329, Reverse329,
    Check329, Criterion329, Memory329, Result329.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S328_ThePlainPanelTheKeptBitAndTheGateThatClosesOnIt
import Definitions.Def_APFSeeker_S327_TheOnePlaceSweepItsTracesAndTheRuleForTheReturnedAnswer
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Any329
end Seeker.Any329
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Binding326
end Seeker.Binding326
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Criterion329
end Seeker.Criterion329
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Depth329
end Seeker.Depth329
namespace Seeker.Factor328
end Seeker.Factor328
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Gate329
end Seeker.Gate329
namespace Seeker.Hand329
end Seeker.Hand329
namespace Seeker.Order329
end Seeker.Order329
namespace Seeker.Panel329
end Seeker.Panel329
namespace Seeker.Relay329
end Seeker.Relay329
namespace Seeker.Reverse329
end Seeker.Reverse329
namespace Seeker.Rival329
end Seeker.Rival329
namespace Seeker.Run329
end Seeker.Run329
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
namespace Seeker.Sum328
end Seeker.Sum328
namespace Seeker.Sum329
end Seeker.Sum329
namespace Seeker.Sweep327
end Seeker.Sweep327
namespace Seeker.Trial329
end Seeker.Trial329
namespace Seeker.Visits329
end Seeker.Visits329

namespace Seeker.Relay329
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
open Cycle326 Factor328 Binding326 Sweep327

/-- No setting or stage argument. The returned heading gives the
    parity that tells whether to apply a half turn to the new flag. -/
def restore (b : Bool) (k : Signs) : Signs :=
  if b then spin (spin k) else k

end Seeker.Relay329

namespace Seeker.Order329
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
open Cycle326 Binding326 Sweep327 Factor328

def stepAt (r : Index → Signs) (z : Signs) := r (entry true z)

def idle (r : Index → Signs) : Prop := ∀ z, r (entry false z) = z

def lamp (b : Bool) (z : Signs) := label false (entry b z)

/-- Two successive ordinary flags are sufficient for the last answer.
    No answer value, hand, decoder, parity function or sum is specified. -/
def short (r : Index → Signs) : Prop :=
  ∀ (i j : Index) (b c : Bool), label false i = label false j →
    lamp b (r i) = lamp c (r j) → r (entry b (r i)) = r (entry c (r j))

end Seeker.Order329

namespace Seeker.Hand329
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
open Order329 Cycle326 Binding326 Sweep327 Factor328 Relay329

def backward (i : Index) := (label false i).swap

end Seeker.Hand329

namespace Seeker.Depth329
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
open Cycle326 Binding326 Sweep327 Order329 Hand329

/-- At least one ordinary cancellation answer leaves the continuation
    undetermined. No pair of visits, preferred hand or return sign is specified. -/
def needs {V : Type*} (r : Index → V) : Prop :=
  ∃ i j, label false i = label false j ∧ r i ≠ r j

/-- Apply a half turn solely to the incoming partner. -/
def half (i : Index) := i + halfStep

def reverses (r : Index → Signs) : Prop :=
  ∀ i j, r i = r j → r (half i) = r (half j)

end Seeker.Depth329

namespace Seeker.Panel329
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
open Factor328 Flag321

/-- The ordinary four cancellation lamps at 0 through 3, with one
    mark for the returned partner at cell 4. No identity wire for the other gates. -/
def side : Expr := selectE (.var 15) (.cross (.var 19)) (.var 19)

def front : Lead :=
  (fun _ => .cross .blank,fun j => if j.val = 4 then side else (panel false).2 j)

def exposed (s : Room) := runAt front s

def insert (w : Offer) := w.append (wireAt front)

end Seeker.Panel329

namespace Seeker.Gate329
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
open Panel329 Factor328 Relay329 Contact326 Flag321

/-- One literal wire for all settings, steps and original launches. -/
def gate : Lead :=
  (fun _ => .cross .blank,fun j =>
    selectE (.var 6)
      (Decode321.choose (fun k => Keep233.cell (restore true k) j))
      (Decode321.choose (fun k => Keep233.cell (restore false k) j)))

def result (s : Room) := runAt gate (exposed s)

def connect (w : Offer) := (Panel329.insert w).append (wireAt gate)

end Seeker.Gate329

namespace Seeker.Run329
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
open Cycle326 Binding326 Sweep327 Gate329 Factor328

/-- The head is the last offer. It is never a closing instruction. -/
def state : List Bool → Signs
  | [] => base
  | b :: l => if b then spin (state l) else state l

def present (b : Bool) (w : Offer) := if b then w.append (nativeWord 0) else w

def prepared (b : Bool) (s : Room) := if b then after 0 s else s

def script (w : Offer) : List Bool → Offer
  | [] => w
  | b :: l => connect (present b (script w l))

def room (s : Room) : List Bool → Room
  | [] => s
  | b :: l => result (prepared b (room s l))

def sourceWord (w : Offer) (l : List Bool) (b : Bool) := present b (script w l)

def sourceRoom (s : Room) (l : List Bool) (b : Bool) := prepared b (room s l)

def flag (b : Bool) (l : List Bool) := label false (entry b (state l))

def mid (w : Offer) (l : List Bool) (b : Bool) := Panel329.insert (sourceWord w l b)

end Seeker.Run329

namespace Seeker.Any329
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
open Panel329 Factor328 Relay329 Contact326 Flag321
open Cycle326 Binding326 Sweep327

/-- The same ordinary panel and same memory mark also allow a rival.
    When idle, every version feeds the partner straight back. -/
def read (f : Signs → Signs) (h : Bool) (d : Signs) : Signs :=
  let a := restore h d
  if oddMark d != h then f (spin (spin (spin a))) else a

/-- One literal wire for all settings, steps and original launches. -/
def gate (f : Signs → Signs) : Lead :=
  (fun _ => .cross .blank,fun j =>
    selectE (.var 6)
      (Decode321.choose (fun k => Keep233.cell (read f true k) j))
      (Decode321.choose (fun k => Keep233.cell (read f false k) j)))

def outRoom (f : Signs → Signs) (s : Room) := runAt (gate f) (exposed s)

def connect (f : Signs → Signs) (w : Offer) := (Panel329.insert w).append (wireAt (gate f))

def chain (f : Signs → Signs) : List Bool → Signs
  | [] => base
  | b :: l => if b then f (chain f l) else chain f l

def script (f : Signs → Signs) (w : Offer) : List Bool → Offer
  | [] => w
  | b :: l => connect f (Run329.present b (script f w l))

def room (f : Signs → Signs) (s : Room) : List Bool → Room
  | [] => s
  | b :: l => outRoom f (Run329.prepared b (room f s l))

end Seeker.Any329

namespace Seeker.Rival329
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
open Cycle326 Binding326 Sweep327 Order329 Hand329

def detour := tab Cycle326.one Cycle326.three base Cycle326.two

def code (f : Signs → Signs) (i : Index) :=
  Any329.read f (decide (i.2.val = 1)) (label false i)

end Seeker.Rival329

namespace Seeker.Sum329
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
open Depth329 Cycle326 Binding326 Order329 Sweep327 Hand329 Sum328
variable {V : Type*} [AddCommGroup V]

def follows (r : Index → Signs) (R : JointM →+ V) : Prop :=
  ∀ i j, r i = r j → R (point i) = R (point j)

def keepsIdle (R : JointM →+ V) : Prop :=
  Function.Injective (fun z => R (point (entry false z)))

end Seeker.Sum329

namespace Seeker.Visits329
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
open Binding326 Sweep327 Order329 Cycle326
open Rival329 (code)
open Any329 (chain)

def rounds : ℕ → List Bool
  | 0 => []
  | n+1 => true :: false :: rounds n

abbrev Visit := Fin 4 × Bool

def idx (f : Signs → Signs) (v : Visit) := entry v.2 (f^[v.1.val] base)

def past (v : Visit) := if v.2 then false :: rounds v.1.val else rounds v.1.val

def atVisit (v : Visit) := v.2 :: past v

def front (f : Signs → Signs) (w : Offer) (v : Visit) :=
  Run329.present v.2 (Any329.script f w (past v))

def reaches (f : Signs → Signs) (s : Room) (v : Visit) :=
  Run329.prepared v.2 (Any329.room f s (past v))

def bare (f : Signs → Signs) (w : Offer) (v : Visit) := Flag321.setting false (front f w v)

def endWord (f : Signs → Signs) (w : Offer) (v : Visit) := Any329.script f w (atVisit v)

end Seeker.Visits329

namespace Seeker.Reverse329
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
open Binding326 Sweep327 Order329 Cycle326 Hand329 Depth329
open Rival329 (code)

/-- This one fixed native closure uses only the current plain flag. -/
def reverseTurn (z : Signs) := spin (spin (spin z))

def script (w : Offer) : List Bool → Offer
  | [] => w
  | b :: l => Preset328.close false (Run329.present b (script w l))

def room (s : Room) : List Bool → Room
  | [] => s
  | b :: l => Preset328.out false (Run329.prepared b (room s l))

/-- Real component entries and imaginary component entries are
    linear functions of the four raw array coefficients. -/
def otherNumber : JointM →+ GaussianInt where
  toFun X := ⟨X 0 1 - X 1 0, X 0 0 + X 1 1⟩
  map_zero' := by ext <;> simp
  map_add' X Y := by ext <;> simp <;> ring

end Seeker.Reverse329

namespace Seeker.Check329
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
open Run329 Cycle326 Binding326 Sweep327 Factor328

def refWord (w : Offer) : List Bool → Offer
  | [] => w
  | b :: l => if b then (refWord w l).append (nativeWord 1) else refWord w l

def refRoom (s : Room) : List Bool → Room
  | [] => s
  | b :: l => if b then after 1 (refRoom s l) else refRoom s l

def bare (w : Offer) (l : List Bool) (b : Bool) := Flag321.setting false (sourceWord w l b)

end Seeker.Check329

namespace Seeker.Criterion329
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
open Binding326 Sweep327 Order329 Cycle326 Depth329 Visits329
open Rival329 (code)
open Sum329 (keepsIdle follows)

def gap (C : NNReal) (x : Room) (w : Offer) (f : Signs → Signs) : Prop :=
  ∃ i j, remaining C x (bare f w i) = remaining C x (bare f w j) ∧
    remaining C x (endWord f w i) ≠ remaining C x (endWord f w j)

variable {V : Type*} [AddCommGroup V]

/-- Only ties of the paid answers on the eight visited prefixes
    are required to give equal additive readings. -/
def atVisits (C : NNReal) (x : Room) (w : Offer) (f : Signs → Signs) (R : JointM →+ V) : Prop :=
  ∀ i j, remaining C x (endWord f w i) = remaining C x (endWord f w j) →
    R (point (idx f i)) = R (point (idx f j))

end Seeker.Criterion329

namespace Seeker.Memory329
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
open Run329 Cycle326 Binding326 Sweep327 Factor328

/-- Competing histories of the same length. Even with a clock the
    binary supplement is fixed up to swapping its names at every length. -/
def works (m : List Bool → Bool) (dec : ℕ → Bool → Signs → Signs) : Prop :=
  ∀ l b, dec l.length (m l) (flag b l) = state (b :: l)

end Seeker.Memory329

namespace Seeker.Result329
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
open Binding326 Cycle326 Order329 Hand329 Trial329 Criterion329 Visits329
open Reverse329 (reverseTurn otherNumber)
open Rival329 (code detour)

/-- Fixed circuits in alternative executions from a single prepared
    cut. Prefixes of each alternating rehearsal form one actual word. -/
def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∀ l : List Bool,
    paid C hr x (Check329.refWord w l) (Check329.refRoom s l) ∧
    paid C hr x (Run329.script w l) (Run329.room s l) ∧
    remaining C x (Run329.script w l) = remaining C x (Check329.refWord w l) ∧
    paid C hr x (Reverse329.script w l) (Reverse329.room s l) ∧
    remaining C x (Reverse329.script w l) = remaining C x (Any329.script reverseTurn w l) ∧
    ∀ b, Persistence307.paid C hr x (Run329.mid w l b)
        (Panel329.exposed (Run329.sourceRoom s l b)) ∧
      (remaining C x (Run329.mid w l b) ⟨gTwo,cellTest90 4⟩ ↔
        Factor328.oddMark (Run329.state l) = true)) ∧
  (∀ f : Signs → Signs, ∀ l, paid C hr x (Any329.script f w l) (Any329.room f s l)) ∧
  (∀ f : Signs → Signs, fourAt f →
    paid C hr x (Any329.script f w (rounds 4)) (Any329.room f s (rounds 4)) ∧
    remaining C x (Any329.script f w (rounds 4)) = remaining C x w ∧
    (short (code f) ∧ gap C x w f ↔ f = spin) ∧
    (∀ R : JointM →+ GaussianInt, atVisits C x w f R → Sum329.keepsIdle R →
        gap C x w f → f = spin ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
          R (knockFirst (knockSecond X)) = -R X)) ∧
  gap C x w spin ∧ gap C x w detour ∧ ¬gap C x w reverseTurn ∧
  atVisits C x w reverseTurn otherNumber ∧
  remaining C x (Run329.script w [false,false]) ≠ remaining C x (Run329.script w [true,true]) ∧
  ∀ u : Offer, remaining C x ((Check329.bare w [false] false).append u) =
    remaining C x ((Check329.bare w [true] true).append u)

end Seeker.Result329
