/-
name: APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_1
title: The updates a ring needs between two settled answers, part 1
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 343 of the packet 350 to 353 (251 sources), Closet seeker/343/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 343, each under the author's own name and, where there is one, the author's own comment: Contact343.untouched,
    Contact343.segment, Contact343.contact, Class343.edges, Class343.advance, Class343.kind, Loss343.live, Loss343.lost, Loss343.accounts,
    Receiver343.device, Receiver343.coord, Receiver343.advances, Trials343.logs, Trials343.offered, Trials343.arrivals, Clock343.samples,
    Clock343.once, Clock343.relative, Clock343.fit, Drives343.reaches, Drives343.send, Drives343.finish, Deadline343.meets,
    Deadline343.returns, Sharp343.forcedAt, Six343.pairBit, Six343.code, Six343.reflect, Six343.recorded, Six343.output, Six343.half,
    Result343.sameAnswers, Result343.achieved, Result343.trial, DriveCount343.count, DriveCount343.noisy.
 Sources, in order: Contact343, Class343, Loss343, Receiver343, Trials343, Clock343, Drives343, Deadline343, Sharp343, Six343, Result343,
    DriveCount343.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S340_TwoCommandsWithoutAResetAndTheSignsTheyReturn
import Definitions.Def_APFSeeker_S335_TheSixReturnChecksTheSixteenOrderedPairsAndTheWordThatMeetsThem
import Definitions.Def_APFSeeker_S341_TheReturnedSignAsABeatAndASide
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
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
namespace Seeker.Axes335
end Seeker.Axes335
namespace Seeker.Class343
end Seeker.Class343
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Clock343
end Seeker.Clock343
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Contact343
end Seeker.Contact343
namespace Seeker.Cross342
end Seeker.Cross342
namespace Seeker.Cut339
end Seeker.Cut339
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Deadline343
end Seeker.Deadline343
namespace Seeker.Drive330
end Seeker.Drive330
namespace Seeker.Drives343
end Seeker.Drives343
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Flow342
end Seeker.Flow342
namespace Seeker.Loss343
end Seeker.Loss343
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Receiver343
end Seeker.Receiver343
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
namespace Seeker.Sharp343
end Seeker.Sharp343
namespace Seeker.Six335
end Seeker.Six335
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Sum328
end Seeker.Sum328
namespace Seeker.Trace341
end Seeker.Trace341
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Trials343
end Seeker.Trials343
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Contact343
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
open Cross342 Flow342 Native331
open SideAndRing (knock)

/-- Any wire is allowed between arrival and sampling. It must leave the
    sixteen old gates intact. Both actual drives may take arbitrary values. -/
def untouched (s u : Room) : Prop :=
  ∀ k, (context89 u.2 k).2 = (context89 s.2 k).2

def segment (i : Bool) (c : Offer) : Offer :=
  ((arrival (Train342.pin i)).append c).append finishWord

/-- The extension must execute, preserve the full task and budget,
    and return the actual paid futures at the next presentation.
    The intervening word is allowed to depend on this particular edge. -/
def contact (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (i : Bool) (v : Offer) : Prop :=
  ∃ (c : Offer) (u : Room), runWith c (atPin (Train342.pin i) s) u ∧
    untouched s u ∧ paid C hr x (w.append (segment i c)) (finishAt u) ∧
    remaining C x (w.append (segment i c)) = remaining C x v

end Seeker.Contact343

namespace Seeker.Class343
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
open Cross342

/-- Each coordinate may stay or turn forward independently. -/
def edges (q : Pattern → Signs) : Prop :=
  (∀ a, adjacent (q a) (q (left a))) ∧ (∀ a, adjacent (q a) (q (right a)))

def advance (x : Bool) (z : Signs) := if x then spin z else z

def kind (x y : Bool) (a : Pattern) :=
  if x then (if y then panelCode true a else a.1) else if y then a.2 else base

end Seeker.Class343

namespace Seeker.Loss343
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
open Class343
variable {I Y : Type}

/-- Each input matters on at least one occasion. The occasions and
    affected registers can be different. -/
def live (R : Pattern → Y) : Prop :=
  (∃ a, R (left a) ≠ R a) ∧ (∃ b, R (right b) ≠ R b)

/-- Any actual collision is enough. No choice of pair is specified. -/
def lost (R : Pattern → Y) : Prop :=
  ∃ a b, a ≠ b ∧ R a = R b

def accounts (R : Pattern → Y) (Q : I → Pattern → Signs) : Prop :=
  ∀ a b, R a = R b ↔ ∀ k, Q k a = Q k b

end Seeker.Loss343

namespace Seeker.Receiver343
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
open Contact343 Loss343

/-- Sixteen actual paid prefixes with one grid and book. Either
    member can be offered once at each of their return cuts. -/
def device (C : NNReal) (hr : Respects C) (x : Room) (v : Family)
    (z : Pattern → Room) : Prop :=
  (∀ a, paid C hr x (v a) (z a)) ∧ (∀ a, (z a).1 = (z home).1) ∧
    ∀ a i, contact C hr x (v a) (z a) i (v (move (member i) a))

def coord (z : Pattern → Room) (k : Fin 2) (a : Pattern) := signAt (z a) k

variable {V : Family} {Z : Pattern → Room}

def advances (Z : Pattern → Room) (k : Fin 2) : Prop :=
  ∀ a i, coord Z k (move (member i) a) = spin (coord Z k a)

end Seeker.Receiver343

namespace Seeker.Trials343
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
open Loss343 Receiver343 Cut339
open Trace341 (visited)

def logs (m : Pattern → List Bool) := ∀ a, visited home (m a) = a

def offered (w : Offer) (m : Pattern → List Bool) : Family :=
  fun a => Train342.word w (m a)

def arrivals (s : Room) (m : Pattern → List Bool) : Pattern → Room :=
  fun a => Train342.room s (m a)

end Seeker.Trials343

namespace Seeker.Clock343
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
open Contact343 Loss343 Receiver343
open APFOccupant.RankFour (fold4)
open APFPaper6.TwoWays (pairOf)
open Six335 Sum328 Axes335
variable {V : Family} {Z : Pattern → Room}

/-- Observe the actual arrival and the drive at the gate sample.
    An arbitrary intervening word may have other internal cuts. -/
def samples (s u : Room) (i : Bool) (k : Fin 2) (n : ℕ) :=
  if n = 0 then (context89 (Flow342.atPin (Train342.pin i) s).2 k).1
  else (context89 u.2 k).1

def once (C : NNReal) (hr : Respects C) (x : Room) (V : Family)
    (Z : Pattern → Room) (k : Fin 2) : Prop :=
  ∀ a i (c : Offer) u, untouched (Z a) u →
    paid C hr x ((V a).append (segment i c)) (Flow342.finishAt u) →
    remaining C x ((V a).append (segment i c)) =
      response C x V (move (member i) a) →
    crossings (context89 (Z a).2 k).1 (samples (Z a) u i k) 2 = 1

/-- Fix the otherwise free origin using this same ring at rest.
    This reads its existing signs, with no physical reset. -/
def relative (Z : Pattern → Room) (k : Fin 2) (a : Pattern) : Signs :=
  spin^[Six335.count (coord Z k home).swap] (coord Z k a)

def fit (Z : Pattern → Room) (k : Fin 2) (R : JointM →+ GaussianInt) : Prop :=
  ∀ a, R (array a) = Keep233.decode (relative Z k a)

end Seeker.Clock343

namespace Seeker.Drives343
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
open Drive330 Native331

def reaches (s t : Room) (k : Fin 2) (u : List Bool) : Prop :=
  let z := Motion330.move (context89 s.2 k) u
  held z ∧ Motion330.seen z = signAt t k

def send (u v : List Bool) : Offer := (program 0 u).append (program 1 v)

def finish (s : Room) (u v : List Bool) := arrive 1 (arrive 0 s u) v

end Seeker.Drives343

namespace Seeker.Deadline343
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
open Cross342 Receiver343 Loss343
open Drives343 (reaches)

def meets (n : ℕ) (s t : Room) (k : Fin 2) : Prop :=
  ∃ u : List Bool, u.length ≤ n ∧ reaches s t k u

def returns (C : NNReal) (hr : Respects C) (x : Room) (V : Family)
    (Z : Pattern → Room) (n : ℕ) : Prop :=
  (∀ a, paid C hr x (V a) (Z a)) ∧ (∀ a, (Z a).1 = (Z home).1) ∧
    ∀ a i k, meets n (Z a) (Z (move (member i) a)) k

variable {V : Family} {Z : Pattern → Room}

end Seeker.Deadline343

namespace Seeker.Sharp343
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
open Deadline343 Receiver343 Loss343
open Clock343 (fit)
open APFOccupant.RankFour (fold4)
variable {V : Family} {Z : Pattern → Room}

def forcedAt (Z : Pattern → Room) (k : Fin 2) : Prop :=
  ∀ a i (u : List Bool), u.length ≤ 4 →
    Drives343.reaches (Z a) (Z (move (member i) a)) k u →
    u = [true,false,false,false]

end Seeker.Sharp343

namespace Seeker.Six343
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
open Deadline343 Loss343
open Motion330 (Raw seen)

/-- Encode each bit by one of two antipodal held states. -/
def pairBit (b : Bool) : Signs := (b,b)

def code (q : Signs) : Pattern := (pairBit q.1,pairBit q.2)

def reflect (a : Pattern) := code (panelCode false a)

def recorded (w : Offer) : Family := fun a =>
  (prep w a).append (wireAt (Wire336.draw reflect))

def output (s : Room) := fun a => Wire336.out reflect (initial s a)

def half : List Bool := [true,false,true,false,false,false]

end Seeker.Six343

namespace Seeker.Result343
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
open Deadline343 Receiver343 Loss343 Trials343
open APFOccupant.RankFour (fold4)
open APFPaper6.TwoWays (pairOf)

/-- Match partitions of complete paid futures. No equality of the
    carrier labels of different encodings is presumed. -/
def sameAnswers (C : NNReal) (x : Room) (V W : Family) :=
  ∀ a b, response C x V a = response C x V b ↔ response C x W a = response C x W b

def achieved (C : NNReal) (hr : Respects C) (x : Room) (V : Family)
    (Z : Pattern → Room) (n : ℕ) : Prop :=
  returns C hr x V Z n ∧ ∀ a i,
    ∃ u j : List Bool, u.length ≤ n ∧ j.length ≤ n ∧
      paid C hr x ((V a).append (Drives343.send u j)) (Drives343.finish (Z a) u j) ∧
      remaining C x ((V a).append (Drives343.send u j)) =
        response C x V (move (member i) a)

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∃ m, logs m) ∧
  (∀ m, logs m →
    let V := offered w m
    let Z := arrivals s m
    device C hr x V Z ∧ achieved C hr x V Z 4 ∧
    live (response C x V) ∧ lost (response C x V) ∧ exactClasses (response C x V) ∧
    ∃ k, advances Z k ∧ Clock343.once C hr x V Z k ∧ Sharp343.forcedAt Z k ∧
      (∃! R : JointM →+ GaussianInt, Clock343.fit Z k R) ∧
      ∀ R : JointM →+ GaussianInt, Clock343.fit Z k R →
        Loss318.exactOn R true ∧
        (∀ X, R (knockFirst X) = R (knockSecond X) ∧
          R (knockFirst (knockSecond X)) = -R X) ∧
        Block342.readAll R = fold4 ∧
        ∀ a b, Block342.readAll R (APFOccupant.RankFour.raw4 a b) = pairOf a b) ∧
  (device C hr x (prep w) (initial s) ∧ achieved C hr x (prep w) (initial s) 4 ∧
    live (response C x (prep w)) ∧ Function.Injective (response C x (prep w))) ∧
  (∀ a, paid C hr x (Cut339.issued false w a) (Cut339.answer false s a)) ∧
  achieved C hr x (Six343.recorded w) (Six343.output s) 6 ∧
  sameAnswers C x (Six343.recorded w) (Cut339.issued false w) ∧
  (∀ n V Z, returns C hr x V Z n → sameAnswers C x V (Cut339.issued false w) → 6 ≤ n) ∧
  ∀ n V Z, returns C hr x V Z n → live (response C x V) → 4 ≤ n

end Seeker.Result343

namespace Seeker.DriveCount343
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
open Train342 (room)
open Motion330 (seen Raw)
open Sharp343 (forcedAt)
open Clock343 (fit)

/-- Count the actual sampled levels of the original drive program.
    A true command toggles the drive before the next gate update. -/
def count (r : Raw) (u : List Bool) :=
  crossings r.1 (fun n => (Motion330.levels r.1 u)[n]?.getD r.1) u.length

def noisy := [true,false,true,true,false]

end Seeker.DriveCount343
