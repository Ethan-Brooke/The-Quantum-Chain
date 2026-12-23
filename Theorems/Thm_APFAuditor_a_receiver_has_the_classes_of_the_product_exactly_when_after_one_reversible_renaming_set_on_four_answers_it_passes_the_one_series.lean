/-
name: APFAuditor_a_receiver_has_the_classes_of_the_product_exactly_when_after_one_reversible_renaming_set_on_four_answers_it_passes_the_one_series
title: A receiver has the classes of the product exactly when, after one reversible renaming set on four answers, it passes the one series
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bookActs, correct: the renaming set from the four answers on the row with the first at rest turns such a receiver into the ordinary one.
 2. iffClock: so to have the classes is exactly to pass after some renaming.
 3. reverseLabel: the receiver with its outputs crossed has the classes and does not pass as it stands.
note: It corrects the reading that covariance alone gives the raw series test. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheRenamingSetFromTheFourAnswersOnTheRowWithTheFirstAtRest
import Theorems.Thm_APFAuditor_two_inputs_with_one_product_are_two_with_one_sum_and_any_finite_part_of_a_faithful_row_can_be_renamed_to_the_second_ring_alone
import Theorems.Thm_APFAuditor_four_positive_questions_at_each_cut_are_enough_to_see_whether_any_fixed_continuation_passes_the_one_series
import Definitions.Def_APFAuditor_AReversibleRenamingOfSettingsTheRowWithTheFirstAtRestAndExactClasses
import Definitions.Def_APFAuditor_FourPositiveQuestionsAtACutAndTheOneSeriesJudgedByThem

set_option autoImplicit false

namespace Seeker.Audit237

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

open Audit236

theorem bookActs {g : Signs → Pattern} (h : Function.Injective g) (z : Signs) :
    book g (g z) = (base,z) := by
  classical
  rw [book,dif_pos h]
  exact (extend g h Finset.univ).choose_spec z (Finset.mem_univ _)

theorem correct {F : Receiver} (h : exactPairs F) :
    Function.Injective (row F) ∧ (book (row F)) ∘ F = direct := by
  have i : Function.Injective (row F) := by
    intro a b e
    have d := (viaPhase _ _).mpr ((h (base,a) (base,b)).mp e)
    rwa [rightRow,rightRow] at d
  refine ⟨i,?_⟩
  funext a
  have e : F a = row F (phase a) :=
    (h _ _).mpr ((viaPhase _ _).mp (rightRow _).symm)
  exact (congrArg (book (row F)) e).trans (bookActs i (phase a))

theorem iffClock (F : Receiver) :
    exactPairs F ↔ ∃ p : Label, clocked (p ∘ F) := by
  constructor
  · intro h
    refine ⟨book (row F),?_⟩
    rw [(correct h).2]
    exact loops working (by decide)
  · rintro ⟨p,r⟩ a d
    exact (show F a = F d ↔ (p ∘ F) a = (p ∘ F) d from ⟨congrArg p,fun e => p.injective e⟩).trans
      (classes (sixteen r).1 a d)

end Seeker.Audit237
