/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_two_earlier_starting_rooms_agree_in_every_admission_test_and_at_every_policy
title: The earlier rooms agree even for adaptive offers with arbitrary budgets
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The earlier rooms agree even for adaptive offers with arbitrary budgets. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_field_partner_at_an_arbitrary_finish_can_be_pulled_back_over_any_typed_word

set_option autoImplicit false

namespace Seeker.Origin248

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

theorem allAnswers {g : Ctx} (d : ℤ) (x : St g) : alike x (partner d x) := by
  refine ⟨rfl,rfl,fun C => ?_,fun _ t => (everyPolicy t d x).symm⟩
  funext w
  exact propext (and_congr_left fun _ => (everyWord d w.2 x).symm)

/-- We can first select an arbitrary typed preparation from the earlier
data. The same exact preparation is selected on the other input. -/
theorem bothStarts {g : Ctx} (choose : St g → Word Fr g gTwo)
    (respects : ∀ x y, alike x y → choose x = choose y)
    (x : St g) (m : Memory) (i : Bool) (a : Executes step (choose x) x (entrance m i)) :
    ∃ y, alike x y ∧ choose x = choose y ∧ Executes step (choose y) y (entrance m (!i)) := by
  obtain ⟨d,p⟩ := reverseInput (choose x)
  have e := allAnswers d x
  have c := respects x _ e
  exact ⟨_,e,c,c ▸ p x m i a⟩

theorem unchanged (m : Memory) (i j : Bool) : tag (entrance m i) = tag (entrance m j) := by
  have v := (Raw243.equalMarks 0 (entrance m i) (entrance m j) rfl).1
  exact congrArg (fun a : Memory =>
    ((readD (context89 a 0)).1 == (readD (context89 a 1)).1)) v

theorem oneMatch (m : Memory) (i : Bool) :
    matched m (!i) ↔ ¬ matched m i := by
  unfold matched
  rw [unchanged m (!i) i]
  have raw (j : Bool) : relative (entrance m j) = j := (rawCorner m j).2.2
  rw [raw,raw]
  cases tag (entrance m i) <;> cases i <;> decide

end Seeker.Origin248
