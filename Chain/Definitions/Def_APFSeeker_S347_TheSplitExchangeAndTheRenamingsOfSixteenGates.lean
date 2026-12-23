/-
name: APFSeeker_S347_TheSplitExchangeAndTheRenamingsOfSixteenGates
title: The split exchange, and the renamings of sixteen gates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 347 of the packet 350 to 353 (251 sources), Closet seeker/347/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 347, each under the author's own name and, where there is one, the author's own comment: Gate347.probe,
    Gate347.mark, Gate347.tap, Gate347.checkPin, Gate347.check, Gate347.unlock, Gate347.both, Gate347.release, Wire347.address,
    Wire347.wire, Wire347.send, Wire347.move, Wire347.forward, Wire347.unitWord, Wire347.one, Split347.part, Split347.split, Split347.half,
    Split347.doneAt, Split347.stage, Split347.packet, Paid347.attempt, Columns347.Slot, Columns347.Role, Columns347.turn, Columns347.opp,
    Columns347.active, Columns347.pair, Columns347.decActive, Columns347.decPair, Columns347.live, Columns347.lands, Twin347.address,
    Twin347.wire, Twin347.send, Twin347.move, Twin347.packet, Twin347.outcome, Twin347.answer, Pair347.A, Pair347.B, Pair347.R,
    Clock347.bothLive, Clock347.endpoint, Clock347.across, Both347.distance, Events347.word, Events347.room, Events347.probe,
    Result347.trial.
 Sources, in order: Gate347, Wire347, Split347, Paid347, Columns347, Twin347, Pair347, Clock347, Both347, Events347, Result347.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S346_TheExchangesThatFollowOneArrivalAndTheCheckBeforeEach
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Definitions.Def_APFSeeker_S344_TheKnockAsARenamingOfGatesAndTheWireThatTradesThem
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Columns347
end Seeker.Columns347
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Cycle331
end Seeker.Cycle331
namespace Seeker.Events347
end Seeker.Events347
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Gate347
end Seeker.Gate347
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Orbit344
end Seeker.Orbit344
namespace Seeker.Paid347
end Seeker.Paid347
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Pair347
end Seeker.Pair347
namespace Seeker.Port331
end Seeker.Port331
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
namespace Seeker.Split347
end Seeker.Split347
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Swap344
end Seeker.Swap344
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Twin347
end Seeker.Twin347
namespace Seeker.Whole335
end Seeker.Whole335
namespace Seeker.Wire342
end Seeker.Wire342
namespace Seeker.Wire344
end Seeker.Wire344
namespace Seeker.Wire346
end Seeker.Wire346
namespace Seeker.Wire347
end Seeker.Wire347

namespace Seeker.Gate347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Port331
open Wire342 (request pendingBit)
open Wire346 (walk)
open Swap344 (readAt)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

/-- Inspect the mismatch between drive B and its old gates. The form
    changes only in the drive cell. A second application restores its value. -/
def probe : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j =>
    if j.val = 9 then request 11 15 19 else .var (2+j.val))

def mark := instruction probe

def tap (s : Room) := push probe s

def checkPin : Offer := Cells151.readCell (.inr 9)

def check := (mark.append checkPin).append mark

def unlock (s : Room) := tap (tap s)

def both := Gate346.check.append check

def release (s : Room) := unlock (Gate346.unlock s)

end Seeker.Gate347

namespace Seeker.Wire347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Swap344
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Wire344 (index atGate)
open Wire342 (pendingBit)
open Orbit344 (src)

/-- Deliver all sixteen forms to the opposite bank. Advance the
    single-drawn layer on the way to A and the other layer on the way to B. -/
def address : Fin 18 → Fin 18 :=
  ![0,15,10,12,13,11,14,16,17,9,1,2,8,7,5,6,3,4]

def wire : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j => .var (2+(address j).val))

def send := instruction wire

def move (s : Room) := push wire s

def forward (b : Bool) (i : Fin 8) : Bool :=
  b == decide (i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7)

def unitWord := Gate346.check.append send

def one (s : Room) := move (Gate346.unlock s)

end Seeker.Wire347

namespace Seeker.Split347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Wire347 Swap344 Native331
open Wire342 (pendingBit)
open Orbit344 (src)
open Wire346 (sample incoming)
open Sense331 (trigger)
open Cycle331 (Rings)

def part (b : Bool) (r : Raw) : Raw :=
  (r.1,fun i => r.2 (if forward b i then src i else i))

def split (r : Raw) : Rings :=
  (part false (trigger r),part true (trigger r))

def half (k : Fin 2) (s : Room) := one (sample k s)

def doneAt (k : Fin 2) (s : Room) := one (half k s)

def stage (k : Fin 2) := (incoming k).append unitWord

def packet (k : Fin 2) := (stage k).append unitWord

end Seeker.Split347

namespace Seeker.Paid347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Wire347 Split347 Swap344
open Wire346 (incoming sample)
open Wire342 (pendingBit)
open Cycle331 (Rings)

def attempt (k : Fin 2) : ℕ → Offer
  | 0 => incoming k
  | n+1 => (attempt k n).append unitWord

end Seeker.Paid347

namespace Seeker.Columns347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)

/-- The two copies of each E4 role. P maps a gate to its supplier. -/
abbrev Slot := Bool × Fin 8

abbrev Role := Fin 8

def turn (d : Bool) (i : Role) : Role :=
  if d then Orbit344.src i else Orbit344.src (Orbit344.src (Orbit344.src i))

def opp (i : Role) : Role := Orbit344.src (Orbit344.src i)

def active (i : Role) : Prop := i = 3 ∨ i = 7 ∨ i = 2 ∨ i = 6

def pair (i j : Role) : Prop :=
  (i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3) ∨ (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0)

instance decActive (i : Role) : Decidable (active i) := by unfold active; infer_instance

instance decPair (i j : Role) : Decidable (pair i j) := by unfold pair; infer_instance

def live (F : Slot → Slot) : Prop := ∀ b : Bool, pair (F (b,3)).2 (F (b,7)).2

def lands (Q : Slot → Slot) (d : Bool) : Prop := ∀ x, (Q x).2 = turn d x.2

end Seeker.Columns347

namespace Seeker.Twin347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Swap344
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Wire344 (index atGate)
open Wire342 (pendingBit)
open Columns347 (turn)
open Gate347 (release)
open Wire346 (incoming sample)

def address (d : Bool) : Fin 18 → Fin 18 :=
  if d then ![0,15,10,17,16,11,14,12,13,9,6,1,8,7,2,5,3,4]
  else ![0,11,14,16,17,15,10,13,12,9,2,5,7,8,6,1,4,3]

def wire (d : Bool) : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j => .var (2+(address d j).val))

def send (d : Bool) := instruction (wire d)

def move (d : Bool) (s : Room) := push (wire d) s

def packet (d : Bool) (k : Fin 2) := ((incoming k).append Gate347.both).append (send d)

def outcome (d : Bool) (k : Fin 2) (s : Room) := move d (release (sample k s))

def answer (d : Bool) (r : Raw) : Raw := (!r.1,r.2 ∘ turn d)

end Seeker.Twin347

namespace Seeker.Pair347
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
open Columns347

abbrev A : Slot := (false,3)

abbrev B : Slot := (true,3)

abbrev R := turn false

variable {Q F G : Slot → Slot} {d : Bool}

end Seeker.Pair347

namespace Seeker.Clock347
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
open Columns347 Pair347
open Interface149 (Phase eight input)
open Wire342 (pendingBit)
variable {P : Slot → Slot} {n : ℕ} {d : Bool}

/-- Both drives have changed and stay fixed. At each proper cut
    both local disagreement bits are positive on all four calibrations. -/
def bothLive (P : Slot → Slot) (n : ℕ) : Prop :=
  ∀ m < n, ∀ (b : Bool) (p : Phase),
    pendingBit (!input p, fun i => eight p (P^[m] (b,i)).2) = true

/-- Require all eight settled gate readings of either quarter,
    with the same count for each of the four initial phases. -/
def endpoint (P : Slot → Slot) (n : ℕ) (d : Bool) : Prop :=
  ∀ (b : Bool) (i : Role) (p : Phase),
    eight p (P^[n] (b,i)).2 = eight p (turn d i)

/-- Either orientation passes the two discrepancy tests in one transfer.
    Each example takes all its roles from the other bank. -/
def across (d : Bool) (x : Slot) : Slot := (!x.1,turn d x.2)

end Seeker.Clock347

namespace Seeker.Both347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Swap344 Twin347
open Pair339 (both)

def distance (d : Bool) : ℕ := if d then 1 else 3

end Seeker.Both347

namespace Seeker.Events347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Swap344 Wire347 Split347 Paid347
open Train342 (pin)

def word (w : Offer) (ls : List Bool) :=
  ls.foldl (fun v i => v.append (packet (pin i))) w

def room (s : Room) (ls : List Bool) :=
  ls.foldl (fun t i => doneAt (pin i) t) s

def probe : Offer := Cells151.readCell (.inr 4)

end Seeker.Events347

namespace Seeker.Result347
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Swap344
open Twin347 (outcome)
open Events347 (room word)

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  synced s ∧
  (∀ k,
    paid C hr x ((w.append (Once346.packet k)).append Events347.probe) (Once346.result k s) ∧
    ¬ remaining C x (w.append (Split347.stage k)) ⟨gTwo,Events347.probe⟩) ∧
  ∀ ls : List Bool,
    let v := word w ls
    let u := room s ls
    paid C hr x v u ∧ synced u ∧
    remaining C x v = remaining C x (Events346.word w ls) ∧
    ∀ k,
      Persistence307.paid C hr x (v.append (Split347.stage k)) (Split347.half k u) ∧
      (¬ held (readAt (Split347.half k u) 0)) ∧ (¬ held (readAt (Split347.half k u) 1)) ∧
      (¬ ∃ t, Executes step Gate347.both (Split347.half k u) t) ∧
      (∀ n, (∃ t, paid C hr x (v.append (Paid347.attempt k n)) t) ↔ n = 2) ∧
      (∀ n, (∃ t, paid C hr x (v.append (Max346.attempt k n)) t) ↔ n = 1) ∧
      remaining C x (v.append (Twin347.packet false k)) ≠
        remaining C x (v.append (Twin347.packet true k)) ∧
      ∀ d, paid C hr x (v.append (Twin347.packet d k)) (outcome d k u) ∧
        (Cross342.via (signAt u 0) (signAt (outcome d k u) 0) ↔ d = true)

end Seeker.Result347
