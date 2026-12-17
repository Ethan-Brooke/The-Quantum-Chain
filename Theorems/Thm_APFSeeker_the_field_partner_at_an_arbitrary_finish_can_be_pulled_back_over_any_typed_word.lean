/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_field_partner_at_an_arbitrary_finish_can_be_pulled_back_over_any_typed_word
title: Every native preparation has a corresponding preparation with the same word and reversed field sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: Every native preparation has a corresponding preparation with the same word and reversed field sign. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierPreparationsOfTheTwoOppositeInputs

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

open Seeker.Source242

/-- Choose the conjugation at the end, then determine one at the
beginning. The choice depends only on the fragment and the desired index. -/
theorem beforeFragment (e : ℤ) {g h : Ctx} (f : Fr g h) :
    ∃ d : ℤ, ∀ x : St g, act f (partner d x) = partner e (act f x) := by
  cases f with
  | marks a f => cases f <;> exact ⟨e,fun _ => rfl⟩
  | knockBoth =>
    refine ⟨e-2,fun x => Prod.ext (Prod.ext rfl ?_) rfl⟩
    have k := conjugateTurn (e-2) x.1.2
    rw [sub_add_cancel] at k
    exact k
  | grid _ f =>
    cases f with
    | rd | rdPair => exact ⟨e,fun _ => rfl⟩
    | tick1 =>
      refine ⟨e-1,fun x => Prod.ext (Prod.ext rfl ?_) rfl⟩
      apply (conjugateFirst (e-1) _ _).trans
      rw [sub_add_cancel]
      rfl
    | tick2 =>
      refine ⟨e-1,fun x => Prod.ext (Prod.ext rfl ?_) rfl⟩
      apply (conjugateSecond (e-1) _ _).trans
      rw [sub_add_cancel]
      rfl
    | mk w p s => exact ⟨e,fun _ => Prod.ext (Prod.ext rfl (wayGain e _ w s p)) rfl⟩
    | mkPair p s => exact ⟨e,fun _ => Prod.ext (Prod.ext rfl (pairGain e _ s p)) rfl⟩

theorem beforeWord (e : ℤ) {g h : Ctx} (w : Word Fr g h) :
    ∃ d : ℤ, ∀ (x : St g) (y : St h), Executes step w x y →
      Executes step w (partner d x) (partner e y) := by
  induction w with
  | nil => exact ⟨e,fun x y a => congrArg (fun z => partner e z) (show x = y from a)⟩
  | cons f w ih =>
    obtain ⟨k,u⟩ := ih
    obtain ⟨d,a⟩ := beforeFragment k f
    refine ⟨d,?_⟩
    rintro x y ⟨_,⟨r,rfl⟩,tail⟩
    exact ⟨_,⟨(fragment d f x).1.mpr r,a x |>.symm⟩,u _ _ tail⟩

theorem otherEntrance (m : Memory) (i : Bool) :
    partner (0-3) (entrance m i) = entrance m (!i) := by
  have h := liftBack 0 (Fork240.cross i i)
  rw [reverseBoth] at h
  have fst := congrArg (fun s : Room => s.1) h
  exact Prod.ext fst rfl

theorem reverseInput {g : Ctx} (w : Word Fr g gTwo) :
    ∃ d : ℤ, ∀ (x : St g) (m : Memory) (i : Bool), Executes step w x (entrance m i) →
      Executes step w (partner d x) (entrance m (!i)) := by
  obtain ⟨d,h⟩ := beforeWord (0-3) w
  refine ⟨d,fun x m i a => ?_⟩
  rw [← otherEntrance]
  exact h x _ a

end Seeker.Origin248
