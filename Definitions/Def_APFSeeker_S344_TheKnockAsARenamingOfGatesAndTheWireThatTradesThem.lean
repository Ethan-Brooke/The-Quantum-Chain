/-
name: APFSeeker_S344_TheKnockAsARenamingOfGatesAndTheWireThatTradesThem
title: The knock as a renaming of gates, and the wire that trades them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 344 of the packet 350 to 353 (251 sources), Closet seeker/344/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 344, each under the author's own name and, where there is one, the author's own comment: Orbit344.src,
    Orbit344.route, Orbit344.weight, Mesh344.corner, Mesh344.feeder, Mesh344.bank, Mesh344.links, Wire344.address, Wire344.wire,
    Wire344.send, Wire344.next, Wire344.index, Wire344.atGate, Swap344.readAt, Swap344.synced, History344.path, Form344.wrap,
    Form344.alter, Form344.label, Result344.trial, Batch344.sleeve, Batch344.mark, Batch344.markedRoom, Batch344.full.
 Sources, in order: Orbit344, Mesh344, Wire344, Swap344, History344, Form344, Result344, Batch344.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_1
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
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
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.History344
end Seeker.History344
namespace Seeker.Mesh344
end Seeker.Mesh344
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
namespace Seeker.Pair339
end Seeker.Pair339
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
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Swap344
end Seeker.Swap344
namespace Seeker.Whole335
end Seeker.Whole335
namespace Seeker.Wire344
end Seeker.Wire344

namespace Seeker.Orbit344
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

/-- Source of each destination gate. The two forward cycles are
    0,1,4,5 and 2,6,3,7. Neither the drive nor any tag is a gate. -/
def src : Fin 8 → Fin 8 := ![5,0,7,6,1,4,2,3]

def route (r : Raw) : Raw := (!r.1, r.2 ∘ src)

def weight (r : Raw) : ℕ := ((Finset.univ : Finset (Fin 8)).filter
    (fun j => r.2 j = true)).card

end Seeker.Orbit344

namespace Seeker.Mesh344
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
open Orbit344
variable {I : Type}

/-- A square on each of two levels. This embeds the role permutation,
    without assigning Euclidean lengths to NOR wires. -/
def corner : Fin 8 → Bool × Bool × Bool :=
  ![(false,false,false),(true,false,false),(false,false,true),(true,true,true),
    (true,true,false),(false,true,false),(true,false,true),(false,true,true)]

/-- A destination chooses one site per role. The choices for any
    one role are a permutation of sites. -/
def feeder (P : Fin 8 → Equiv.Perm I) (u : I × Fin 8) := (P u.2 u.1,src u.2)

def bank (P : Fin 8 → Equiv.Perm I) (p : I → Raw) (a : I) : Raw :=
  (!(p a).1,fun i => (p (P i a)).2 (src i))

def links (i : Fin 8) : Equiv.Perm (Fin 2) :=
  if i = 0 ∨ i = 2 then Equiv.swap 0 1 else Equiv.refl _

end Seeker.Mesh344

namespace Seeker.Wire344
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
open Native331
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

/-- A routing of the sixteen raw gates. The two drives stay local
    and toggle. At each ring destinations 0 and 2 read the other ring. -/
def address : Fin 18 → Fin 18 :=
  ![0,15,1,17,7,2,5,3,4,9,6,10,8,16,11,14,12,13]

def wire : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j =>
    if j.val = 0 ∨ j.val = 9 then .cross (.var (2+j.val))
    else .var (2+(address j).val))

def send := instruction wire

def next (s : Room) := push wire s

def index (b : Bool) (i : Fin 8) : Fin 18 :=
  if b then ⟨i.val+10,by omega⟩ else ⟨i.val+1,by omega⟩

def atGate (s : Room) (b : Bool) (i : Fin 8) := s.2.2 (index b i)

end Seeker.Wire344

namespace Seeker.Swap344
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
open Native331 Mesh344

def readAt (s : Room) (i : Fin 2) := context89 s.2 i

def synced (s : Room) := readAt s 0 = readAt s 1

end Seeker.Swap344

namespace Seeker.History344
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
open Wire344 (send)

def path (w : Offer) : ℕ → Offer
  | 0 => w
  | n+1 => (path w n).append send

end Seeker.History344

namespace Seeker.Form344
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
open Native331
open Wire344 (atGate)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

/-- A local change of literal syntax, leaving every Boolean reading fixed. -/
def wrap (j : Fin 18) : Wire twoModulators.dims :=
  (fun i => .var i.val,fun i =>
    if i.val = j.val then .cross (.cross (.var (2+i.val))) else .var (2+i.val))

def alter (s : Room) := push (wrap 1) s

def label := instruction (wrap 1)

end Seeker.Form344

namespace Seeker.Result344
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
open Swap344 History344
open Wire344 (atGate send)

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  ∃ (v : Offer) (t : Room),
    (v = w ∨ v = w.append Form344.label) ∧
    paid C hr x v t ∧ t.1 = s.1 ∧ remaining C x v = remaining C x w ∧
    atGate t false 0 ≠ atGate t true 0 ∧
    (∀ n : ℕ,
      let u := Wire344.next^[n] t
      paid C hr x (path v n) u ∧ u.1 = t.1 ∧
      patternOf u = Pair339.both^[n] (patternOf s) ∧
      (∀ i, readAt (Wire344.next u) i = knock (readAt u i)) ∧
      ∀ i, remaining C x (path v (n+1)) =
        remaining C x ((path v n).append (Flow342.give i))) ∧
    (∀ b i, atGate (Wire344.next^[4] t) b i = atGate t (!b) i ∧
      atGate (Wire344.next^[8] t) b i = atGate t b i) ∧
    Wire344.next^[4] t ≠ t ∧ remaining C x (path v 4) = remaining C x w

end Seeker.Result344

namespace Seeker.Batch344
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
open Native331 Swap344 History344
open Wire344 (atGate)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

/-- One fixed preparation. Preserve both drives and every gate value.
    The two kinds of syntax are available in the native wire language. -/
def sleeve : Wire twoModulators.dims :=
  (fun i => .var i.val,fun i =>
    if i.val = 0 ∨ i.val = 9 then .var (2+i.val)
    else if i.val < 9 then .cross (.cross (.var (2+i.val)))
    else .beside .blank (.var (2+i.val)))

def mark := instruction sleeve

def markedRoom (s : Room) := push sleeve s

def full (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  let v := w.append mark
  let t := markedRoom s
  paid C hr x v t ∧ t.1 = s.1 ∧ rings t = rings s ∧ remaining C x v = remaining C x w ∧
  (∀ n : ℕ, paid C hr x (path v n) (Wire344.next^[n] t) ∧
    (Wire344.next^[n] t).1 = s.1 ∧ patternOf (Wire344.next^[n] t) = Pair339.both^[n] (patternOf s) ∧
    ∀ i, remaining C x (path v (n+1)) = remaining C x ((path v n).append (Flow342.give i))) ∧
  (∀ b i, atGate (Wire344.next^[4] t) b i = atGate t (!b) i ∧
    (∀ j, atGate (Wire344.next^[4] t) b i ≠ atGate t b j) ∧
    atGate (Wire344.next^[8] t) b i = atGate t b i) ∧
  remaining C x (path v 4) = remaining C x w

end Seeker.Batch344
