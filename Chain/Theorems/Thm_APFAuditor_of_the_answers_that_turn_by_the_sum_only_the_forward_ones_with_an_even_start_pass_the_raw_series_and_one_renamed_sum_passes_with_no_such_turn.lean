/-
name: APFAuditor_of_the_answers_that_turn_by_the_sum_only_the_forward_ones_with_an_even_start_pass_the_raw_series_and_one_renamed_sum_passes_with_no_such_turn
title: Of the answers that turn by the sum, only the forward ones with an even start pass the raw series, and one renamed sum passes with no such turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. oddStart, rawCriterion: with the other ring at rest, an answer that turns by the sum passes the raw series exactly when it turns forward and starts at nought or at a half.
 2. clockFromRow, noConverse: a sum with its values renamed passes, and no fixed turns act on it.
note: So covariance and the raw series test are not one condition. After a renaming both give the classes of the product. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AStartTurnedByTheSumAndASumWithItsValuesRenamed
import Theorems.Thm_APFAuditor_if_the_seconds_knock_and_the_changing_over_each_act_on_a_one_ring_answer_by_a_fixed_turn_the_changing_over_does_nothing_and_the_answer_is_the_product
import Definitions.Def_APFAuditor_AOneRingAnswerOnWhichTheSecondsKnockAndTheChangingOverActByFixedTurns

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

variable {u : Offer} {F : Receiver}

open Seeker.Fifth321 (oldBit)

theorem oddStart (d z : Signs) (h : d = Cycle326.one ∨ d = Cycle326.three)
    (u : cut (affine d z) 2 ≠ cut (affine d z) 0) :
    d = Cycle326.one ∧ (z = base ∨ z = Cycle326.two) := by
  rcases z with ⟨i,j⟩
  rcases h with rfl|rfl <;> revert u <;> cases i <;> cases j <;> decide

theorem clockFromRow (r : Signs → Signs)
    (go : ∀ z : Signs, (r ∘ spin)^[4] z = z)
    (different : (r ∘ spin)^[2] (r base) ≠ r base) :
    clocked (fun a => (base,r (phase a))) := by
  let G : Receiver := fun a => (base,r (phase a))
  have mv (z m : Signs) : nextAt G m (base,z) = (base,(r ∘ spin) z) := by
    change (base,r (phase (offerAt m (base,z)))) = _
    rw [shifted,rightRow]
    rfl
  have g : G rest = (base,r base) := rfl
  have half : nextAt G base (nextAt G base (G rest)) ≠ G rest := by
    rw [g,mv,mv]
    exact fun k => different (congrArg Prod.snd k)
  refine loops ⟨?_,rest,half⟩ half
  intro a m
  unfold tail3
  change nextAt G base (nextAt G base (nextAt G base (nextAt G m (base,r (phase a))))) =
    (base,r (phase a))
  rw [mv,mv,mv,mv]
  exact congrArg (fun k => (base,k)) (go _)

theorem rawCriterion {R : Pattern → Signs} {d e : Signs} (h : carries R d e)
    (g : R (base,Cycle326.two) ≠ R rest) :
    clocked (fun a => (base,R a)) ↔
    d = Cycle326.one ∧ (R rest = base ∨ R rest = Cycle326.two) := by
  have eq : (fun a => (base,R a)) = affine d (R rest) :=
    funext (fun a => congrArg (fun z => (base,z)) (value566 h a))
  rw [eq]
  refine ⟨fun t => oddStart d (R rest) (answer566 h g).2.1 t.2,?_⟩
  rintro ⟨rfl,z⟩
  rcases z with z|z <;> rw [z] <;> unfold affine <;>
    apply clockFromRow
  · intro a
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> decide
  · decide
  · intro a
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> decide
  · decide

theorem noConverse :
    clocked (fun a => (base,zig (phase a))) ∧
    ¬ ∃ d e, carries (zig ∘ phase) d e := by
  refine ⟨clockFromRow zig ?_ (by decide),?_⟩
  · intro a
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> decide
  · rintro ⟨d,e,h⟩
    have k := h.1 base base
    have j := h.1 base Cycle326.one
    rcases d with ⟨i,l⟩
    revert k j
    cases i <;> cases l <;> decide

end Seeker.Audit237
