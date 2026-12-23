/-
name: APFAuditor_the_whole_answer_can_be_split_over_two_rings_and_a_receiver_that_shows_the_right_ring_but_keeps_more_is_caught_by_its_next_use
title: The whole answer can be split over two rings, and a receiver that shows the right ring but keeps more is caught by its next use
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bothUsed: a receiver passes with two values on each ring, so no ring alone need carry the answer.
 2. nextShows, twoSigns: if only the shown ring was checked by the Seeker's six scans, its next use without a reset tells every extra distinction kept.
 3. detect, namedControls: a series of four uses catches the eight-class and sixteen-class receivers of Seeker 336 by one paid question, and passes the two that are right.
note: Item 2 rests on the six scans of Seeker 335. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheRestingPairASeriesOfFourUnevenUsesAndAReceiverSplitOverTwoRings
import Theorems.Thm_APFAuditor_once_the_row_with_the_first_member_at_rest_is_read_every_pair_is_read_and_there_is_one_reading_of_sums_with_exactly_the_kernel_of_the_product
import Definitions.Def_APFAuditor_AReadingSetOnTheRowWithTheFirstMemberAtRestAndTheReceiverThatAnswersOnTheFirstRing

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

open Answer336 Extra336

open Seeker.Fifth321 (oldBit)

theorem bothUsed : passes splitWire ∧
    (∀ a, (splitWire a).1 = base ∨ (splitWire a).1 = Cycle326.two) ∧
    (∀ a, (splitWire a).2 = base ∨ (splitWire a).2 = Cycle326.one) := by
  have u (z : Signs) : ((splitCode z).1 = base ∨ (splitCode z).1 = Cycle326.two) ∧
      ((splitCode z).2 = base ∨ (splitCode z).2 = Cycle326.one) := by
    rcases z with ⟨i,j⟩
    cases i <;> cases j <;> decide
  refine ⟨⟨fun a m => ?_,rest,by decide⟩,fun a => (u (phase a)).1,fun a => (u (phase a)).2⟩
  change tail3 splitWire (nextAt splitWire m (splitCode (phase a))) = splitCode (phase a)
  generalize phase a = z
  rcases m with ⟨i,j⟩
  rcases z with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- If only the displayed ring was checked by the six earlier scans, its
    very next use without reset exposes every extra distinction of the pair. -/
theorem nextShows (F : Receiver) (six : Six335.sixRuns (fun z => (F z).2)) (a b : Pattern) :
    F a = F b ↔ (F a).2 = (F b).2 ∧
       (nextAt F base (F a)).2 = (nextAt F base (F b)).2 := by
  refine ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨e,j⟩
  have u := (Six335.exactly _ Six335.live _ _).mpr
    ((Six335.exactly _ six (offerAt base (F a)) (offerAt base (F b))).mp j)
  change phase ((F a).1,spin (F a).2) = phase ((F b).1,spin (F b).2) at u
  rw [e] at u
  have sep (x y z : Signs) : phase (x,z) = phase (y,z) → x = y := by
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases z with ⟨o,n⟩
    cases i <;> cases j <;> cases k <;> cases l <;> cases o <;> cases n <;> decide
  exact Prod.ext (sep _ _ _ u) e

theorem twoSigns (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) (six : Six335.sixRuns (fun z => (F z).2)) (a d : Pattern) :
    remaining C x (delivery F w a) = remaining C x (delivery F w d) ↔
      signAt (arrived F s a) 1 = signAt (arrived F s d) 1 ∧
      signAt (endRoom F s a [base]) 1 = signAt (endRoom F s d [base]) 1 := by
  have atEnd (z : Pattern) (ms : List Signs) :
      signAt (endRoom F s z ms) 1 = (traceAt F z ms).2 :=
    congrArg Prod.snd (actual p f b F z ms).2.2
  have startSig (z : Pattern) : signAt (arrived F s z) 1 = (F z).2 := atEnd z []
  rw [startSig,startSig,atEnd,atEnd]
  exact (profiles p f b F a d [] []).trans (nextShows F six a d)

theorem detect (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) (v : (F rest).2.2 = false)
    (u : (traceAt F rest uneven).2.2 = true) : richer C hr x w s F := by
  obtain ⟨d,_,h⟩ := actual p f b F rest []
  obtain ⟨k,_,j⟩ := actual p f b F rest uneven
  have i : (signAt (arrived F s rest) 1).2 = false :=
    (congrArg (fun z : Pattern => z.2.2) h).trans v
  have g : (signAt (endRoom F s rest uneven) 1).2 = true :=
    (congrArg (fun z : Pattern => z.2.2) j).trans u
  have e : ¬ remaining C x (delivery F w rest) ⟨gTwo,oldBit⟩ :=
    fun a => Bool.false_ne_true (i.symm.trans ((Serial326.actualRead d).1.mp a))
  have pos := (Serial326.actualRead k).1.mpr g
  refine ⟨fun l => e ?_,e,pos,(Serial326.actualRead k).2 g⟩
  rw [← l.1 rest Cycle326.one]
  exact pos

theorem namedControls (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    test C x w (output clear) ∧ test C x w splitWire ∧
    ¬ remaining C x (series (output clear) w rest uneven) ⟨gTwo,oldBit⟩ ∧
    richer C hr x w s (output extra) ∧ richer C hr x w s (output Prod.fst) := by
  refine ⟨(testIff p f b _).mpr working,(testIff p f b _).mpr bothUsed.1,?_,
    detect p f b _ (by decide) (by decide),detect p f b _ (by decide) (by decide)⟩
  rw [show remaining C x (series (output clear) w rest uneven) =
      remaining C x (delivery (output clear) w rest) from
      ((testIff p f b _).mpr working).1 rest Cycle326.one]
  obtain ⟨d,_,h⟩ := actual p f b (output clear) rest []
  have i : (signAt (arrived (output clear) s rest) 1).2 = false :=
    congrArg (fun z : Pattern => z.2.2) h
  exact fun a => Bool.false_ne_true (i.symm.trans ((Serial326.actualRead d).1.mp a))

end Seeker.Audit236
