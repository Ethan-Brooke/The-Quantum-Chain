/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_every_native_continuation_after_cancellation_also_runs_without_cancellation
title: Every fixed native continuation of the cancelling finish runs on the other finish and agrees in both directions on the three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: Every fixed native continuation of the cancelling finish runs on the other finish and agrees in both directions on the three keys. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_adding_two_fields_with_matching_tests_cannot_create_a_new_continuation
import Theorems.Thm_APFSeeker_the_cancelling_finish_is_a_sum_of_the_other_and_its_conjugate_up_to_scale
import Theorems.Thm_APFSeeker_the_reverse_sum_uses_the_reflection_that_preserves_the_old_home_keys

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

/-- No address restriction, even on arbitrarily interleaved mark and field operations. -/
theorem forward {g : Ctx} (m : Memory) (w : Word Fr gTwo g) :
    can w (finish m true) → can w (finish m false) := by
  obtain ⟨v,nz,h⟩ := conjugateSum m
  apply weighted w _ _ (Source242.partner 0 (finish m false))
    (3,0) (-2,2) v (by decide) (by decide) nz (charge w) (Finset.Subset.refl _)
    _ (Order264.sameKept m) h
  intro g u _
  exact (Source242.everyWord 0 u _).symm

theorem reverse {g : Ctx} (m : Memory) (w : Word Fr gTwo g) (p : charge w ⊆ keys) :
    can w (finish m false) → can w (finish m true) := by
  obtain ⟨book,marks⟩ := Order264.sameKept m
  apply weighted w _ _ (flip (finish m true))
    (4,0) (-4,1) (-2,2) (by decide) (by decide) (by decide) keys p
    _ ⟨book.symm,marks.symm⟩ (reflectSum m)
  intro g u pay
  exact Fork240.oldOnly u _ _ pay rfl rfl rfl

theorem stepData {g h : Ctx} (f : Fr g h) {x y : St g} (k : kept x y) :
    kept (act f x) (act f y) := by
  obtain ⟨b,c⟩ := k
  cases f with
  | marks a f => exact ⟨b,congrArg (APFMark.Words.act f) c⟩
  | knockBoth a => exact ⟨b,congrArg
      (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) c⟩
  | @grid a a' m f =>
    cases f with
    | rd | rdPair | tick1 | tick2 => exact ⟨b,c⟩
    | mk w p s => exact ⟨congrArg
        (fun u : TiedGrid.Rc → Bool => Function.update u (TiedGrid.wayRec w a p s) true) b,c⟩
    | mkPair p s => exact ⟨congrArg
        (fun u : TiedGrid.Rc → Bool => Function.update u (TiedGrid.pairRec a p s) true) b,c⟩

theorem wordData {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (k : kept x y) (a : Executes step w x u) (b : Executes step w y v) : kept u v := by
  induction w with
  | nil =>
    change x = u at a
    change y = v at b
    exact a ▸ b ▸ k
  | cons f _ ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := a
    obtain ⟨_,⟨_,rfl⟩,b⟩ := b
    exact ih (stepData f k) a b

theorem task {x y : Room} (C : NNReal) (hr : Respects C) (k : kept x y) :
    satisfies C hr x ↔ satisfies C hr y :=
  ⟨fun a => Fork240.keptTask C hr x y a (congrFun k.1.symm _) k.2.symm,
    fun b => Fork240.keptTask C hr y x b (congrFun k.1 _) k.2⟩

end Seeker.Next265
