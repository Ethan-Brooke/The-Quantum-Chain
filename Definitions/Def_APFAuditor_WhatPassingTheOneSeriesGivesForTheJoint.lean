/-
name: APFAuditor_WhatPassingTheOneSeriesGivesForTheJoint
title: What passing the one series gives for the joint
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 readAt: a row's reading asked on a separate paid continuation. jointConclusion: the list of what follows. finding: that list with the controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhereAPairStandsInTheOneSeriesAndTheMirroredReceiver
import Theorems.Thm_APFAuditor_in_one_passing_series_each_pair_is_given_once_and_answered_as_it_would_be_alone_and_a_mirrored_receiver_agrees_at_every_even_cut_and_fails_at_an_odd_one

set_option autoImplicit false

namespace Seeker.Audit236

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

open Whole335 Cycle326 Contact326

open Seeker.Fifth321 (oldBit)

open Answer336 Extra336

variable {F : Receiver}

/-- The calibration can itself be read on a separate paid continuation
    of each occurrence. It is never inserted into the return experiment. -/
def readAt (C : NNReal) (hr : Respects C) (x : Room) (w : Offer)
    (F : Receiver) (r : Pattern → Signs) (a : Pattern) : Prop :=
  ∃ (v : Offer) (y t : Room),
    Inside335.starts v (series F w rest tape) ∧
    paid C hr x v y ∧ patternOf y = F a ∧
    paid C hr x (v.append (wireAt (Wire336.draw (fun z => (base,r z))))) t ∧
    signAt t 1 = phase a

def jointConclusion (C : NNReal) (hr : Respects C) (x : Room) (w : Offer)
    (s : Room) (F : Receiver) : Prop :=
  (∀ a, occurs C hr x w s F a) ∧
  (∀ a d, remaining C x (delivery F w a) = remaining C x (delivery F w d) ↔
    productReading (array a) = productReading (array d)) ∧
  (∀ a d, remaining C x (delivery F w (spin a,d)) = remaining C x (delivery F w (a,spin d)) ∧
    remaining C x (delivery F w (spin a,spin d)) ≠ remaining C x (delivery F w (a,d))) ∧
  (∃ r, anchored F r ∧ (∀ a, readAt C hr x w F r a) ∧
    (∃! R : JointM →+ GaussianInt, ∀ a, R (array a) = decode (r (F a)))) ∧
  Loss318.exactOn Numbers328.numeric true ∧
  ∀ X, Numbers328.numeric (knockFirst X) = Numbers328.numeric (knockSecond X) ∧
    Numbers328.numeric (knockFirst (knockSecond X)) = -Numbers328.numeric X

def finding (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∀ F, paid C hr x (series F w rest tape) (endRoom F s rest tape) ∧
    (∀ n, Inside335.starts (series F w rest (tape.take n)) (series F w rest tape)) ∧
    (oneRun C x w F → jointConclusion C hr x w s F)) ∧
  oneRun C x w direct ∧ oneRun C x w splitWire ∧ ¬ oneRun C x w opposite ∧
  (∀ i : Fin 9, remaining C x (series opposite w rest (tape.take (2*i.val))) =
      remaining C x (series direct w rest (tape.take (2*i.val)))) ∧
  ¬ remaining C x (series direct w rest (tape.take 5)) ⟨gTwo,oldBit⟩ ∧
  paid C hr x ((series opposite w rest (tape.take 5)).append oldBit)
      (endRoom opposite s rest (tape.take 5)) ∧
  richer C hr x w s (output extra) ∧ richer C hr x w s (output Prod.fst)

end Seeker.Audit236
