/-
name: APFAuditor_on_both_original_launches_a_receiver_that_passes_the_one_series_has_the_classes_of_the_product_one_shared_turn_and_one_reading_of_sums
title: On both original launches, a receiver that passes the one series has the classes of the product, one shared turn, and one reading of sums
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. optional: the reading of a row can itself be asked, on a separate paid continuation at each visit.
 2. transfer: passing gives, for the original service: every pair visited, the classes of the product, a turn of the one passed to the other with nothing changed, both turned told from neither, and the one reading of sums.
 3. result, named: with the two receivers that pass and the mirrored one that fails, on both named launches.
note: "The original service" keeps its whole task, writer, carrier and price. That a use of the joint must pass is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhatPassingTheOneSeriesGivesForTheJoint
import Theorems.Thm_APFAuditor_in_one_passing_series_each_pair_is_given_once_and_answered_as_it_would_be_alone_and_a_mirrored_receiver_agrees_at_every_even_cut_and_fails_at_an_odd_one
import Definitions.Def_APFAuditor_WhereAPairStandsInTheOneSeriesAndTheMirroredReceiver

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

theorem optional (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (h : oneRun C x w F) {r : Pattern → Signs} (k : anchored F r) (a : Pattern) :
    readAt C hr x w F r a := by
  obtain ⟨v,t,y,d,_,_,_,j,_,e,_⟩ := each p f b h a
  obtain ⟨o,_,u⟩ := Wire336.run j (fun z => (base,r z))
  rw [e,calibrated (sixteen ((observed p f b F).mp h)).1 k] at u
  exact ⟨_,y,_,d,j,e,o,congrArg Prod.snd u⟩

theorem transfer (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (h : oneRun C x w F) : jointConclusion C hr x w s F := by
  have k := (sixteen ((observed p f b F).mp h)).1
  have e := paidClasses p f b F ((testIff p f b F).mpr k)
  obtain ⟨r,d⟩ := anchorExists k
  obtain ⟨j,y,z⟩ := allHeld k d
  refine ⟨each p f b h,e,?_,⟨r,d,optional p f b h d,j⟩,y,z⟩
  intro a t
  obtain ⟨u,v,_⟩ := Six335.shared _ Six335.live a t
  exact ⟨(e _ _).mpr ((Six335.exactly _ Six335.live _ _).mp u),
    fun eq => v ((Six335.exactly _ Six335.live _ _).mpr ((e _ _).mp eq))⟩

theorem result (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    finding C hr x w s := by
  obtain ⟨l,r,j,k,t,u⟩ := contrast p f b
  exact ⟨fun F => ⟨(actual p f b F rest tape).1,prefixBound F w,transfer p f b⟩,
    l,r,j,k,t,u,(namedControls p f b).2.2.2⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      finding C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Joint335.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,result p l r⟩

end Seeker.Audit236
