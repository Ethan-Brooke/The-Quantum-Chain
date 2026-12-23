/-
name: APFAuditor_TheQuestionAtCell10AfterTheFirstCutOfThreeOffers
title: The question at cell 10 after the first cut of three offers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 245, 21 December 2026, Closet auditor/245, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 ask: the question. checks: what each offer answers.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheComparisonsOnFourGatesAfterTheFirstTransfer
import Theorems.Thm_APFAuditor_two_comparisons_on_the_first_transfer_of_a_fixed_routing_make_it_the_whole_forward_quarter_and_one_transfer_is_then_the_first_calibrated_one

set_option autoImplicit false

namespace Seeker.Auditor245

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

open Split347 (half stage)

open Native331 (rings)

def ask : Offer := Cells151.readCell (.inr 10)

def checks (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) (k : Fin 2) : Prop :=
  paid C hr x ((w.append (Twin347.packet true k)).append ask) (outcome true k s) ∧
  paid C hr x (w.append (Twin347.packet false k)) (outcome false k s) ∧
  ¬ remaining C x (w.append (Twin347.packet false k)) ⟨gTwo,ask⟩ ∧
  Persistence307.paid C hr x (w.append (stage k)) (half k s) ∧
  ¬ remaining C x (w.append (stage k)) ⟨gTwo,ask⟩ ∧
  paid C hr x ((w.append (Split347.packet k)).append ask) (Split347.doneAt k s) ∧
  remaining C x (w.append (Split347.packet k)) = remaining C x (w.append (Twin347.packet true k))

end Seeker.Auditor245
