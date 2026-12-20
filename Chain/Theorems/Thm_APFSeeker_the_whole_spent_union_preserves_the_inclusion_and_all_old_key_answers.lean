/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_whole_spent_union_preserves_the_inclusion_and_all_old_key_answers
title: The original executed histories have ordered futures with matching recorded answers and full task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The original executed histories have ordered futures with matching recorded answers and full task. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_native_continuation_after_cancellation_also_runs_without_cancellation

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

theorem served (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i t : Bool) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo (start m t false) sameWord.val ∧
    history C hr (start m t false) Coupling.trial (finish m t) keys 3 ∧
    history C hr (src m) (cornerPath m i t) (finish m t) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i t⟩ ∧
    (cls C (written (start m t false)) = (alignTwo C hr site).carrier ↔ t = true) := by
  obtain ⟨o,p,q,_,u,v,_,_,_,h,w,_,_,_,_,c,_⟩ := Order264.independent C hc hr m i t
  exact ⟨o,p,q,u,v,h,w,c⟩

theorem budget (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) {g : Ctx} (w : Word Fr gTwo g) :
    paid C m i t w ↔ can w (finish m t) ∧
      calibration gTwo (keys ∪ charge w) ≤ cap C gTwo :=
  (served C hc hr m i t).2.2.2.2.2.1.2.2.2.2.2 w

theorem inclusion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i j : Bool) {g : Ctx} (w : Word Fr gTwo g) :
    paid C m i true w → paid C m j false w := by
  rw [budget C hc hr,budget C hc hr]
  exact fun a => ⟨forward m w a.1,a.2⟩

theorem old (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i j : Bool) {g : Ctx} (w : Word Fr gTwo g)
    (pay : charge w ⊆ keys) : paid C m i true w ↔ paid C m j false w := by
  rw [budget C hc hr,budget C hc hr]
  exact and_congr ⟨forward m w,reverse m w pay⟩ Iff.rfl

theorem sameAnswer {g : Ctx} (m : Memory) (w : Word Fr gTwo g) {x y : St g}
    (a : Executes step w (finish m true) x) (b : Executes step w (finish m false) y) :
    kept x y ∧ ∀ d : Dist g, d.val x = d.val y := by
  have k := wordData w (show kept (finish m true) (finish m false) from
    Order264.sameKept m) a b
  refine ⟨k,?_⟩
  rintro ⟨d,⟨i,rfl⟩|⟨i,rfl⟩⟩
  · rcases i with i|i <;> exact congrFun k.1 _
  · exact congrArg (fun z => APFMark.Inside.sideAt g.2.dims g.2.content i z) k.2

theorem preservingTask (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i j : Bool) (w : Word Fr gTwo gTwo) {x : Room}
    (ok : paid C m i true w) (ex : Executes step w (finish m true) x)
    (met : satisfies C hr x) :
    paid C m j false w ∧ ∃ y, Executes step w (finish m false) y ∧
      satisfies C hr y ∧ kept x y ∧ ∀ d : Dist gTwo, d.val x = d.val y := by
  obtain ⟨y,b⟩ := forward m w ⟨x,ex⟩
  have k := sameAnswer m w ex b
  exact ⟨inclusion C hc hr m i j w ok,y,b,(task C hr k.1).mp met,k⟩

end Seeker.Next265
