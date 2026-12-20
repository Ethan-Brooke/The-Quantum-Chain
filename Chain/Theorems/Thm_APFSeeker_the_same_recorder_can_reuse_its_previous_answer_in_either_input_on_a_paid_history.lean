/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_same_recorder_can_reuse_its_previous_answer_in_either_input_on_a_paid_history
title: One recorder takes its own result in either position for any three held signs at the original price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: One recorder takes its own result in either position for any three held signs at the original price.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_both_native_recorders_produce_a_reusable_sign_in_the_second_held_place
import Theorems.Thm_APFSeeker_the_receiver_interchanges_the_two_interiors_without_changing_the_task_or_the_paid_set

set_option autoImplicit false

namespace Seeker.Join235

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234

/-- Chosen zero to three native turns on slot zero suffice.
The existing answer in slot one is retained. No third owner is assumed. -/
theorem reload {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (c : Signs) :
    ∃ (u : Word Fr gTwo gTwo) (z : Room), paid C hr x (w.append u) z ∧
      z.1 = s.1 ∧ signAt z 0 = c ∧ signAt z 1 = signAt s 1 := by
  refine cycleThrough (fun b => ∃ (u : Word Fr gTwo gTwo) (z : Room),
    paid C hr x (w.append u) z ∧ z.1 = s.1 ∧ signAt z 0 = b ∧ signAt z 1 = signAt s 1)
    ?_ (signAt s 0) ?_ c
  · intro b y
    obtain ⟨u,z,t,r,m,n⟩ := y
    refine ⟨u.append (nativeWord 0),after 0 z,?_,r,?_,(signOther z 0 1 (by decide)).trans n⟩
    · rw [← Word.append_assoc]
      exact turnPaid t 0
    · rw [signTurn z t.2.2.1.2.2 0,m]
  · exact ⟨.nil gTwo,s,appendPaid p _ rfl p.2.2.1 (Finset.empty_subset _),rfl,rfl,rfl⟩

theorem arranged (diff left : Bool) (a b c : Signs) (t : Room)
    (eq : (signAt t 0,signAt t 1) = inputPair left (again diff a b) c) :
    onPair (result diff) t = second diff left a b c := by
  unfold onPair
  rw [show signAt t 0 = _ from congrArg Prod.fst eq,
    show signAt t 1 = _ from congrArg Prod.snd eq]
  rfl

theorem realize {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff left : Bool) (a b c : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), process hr x s diff left a b c v t := by
  obtain ⟨v,y,q,g,h,k,_⟩ := sixteen p a b
  obtain ⟨g1,_,answer⟩ := outgoing diff y
  rw [h,k] at answer
  have m := recordPaid q diff
  obtain ⟨u,z,n,d,t,r⟩ := reload m c
  obtain ⟨j,g2,slots⟩ := feedPaid n left
  rw [t,r,answer] at slots
  refine ⟨_,_,⟨v,u,y,z,q,g,h,k,m,answer,rfl,n,t,r,rfl⟩,
    j,g2.trans (d.trans (g1.trans g)),slots,recordPaid j diff,?_⟩
  rw [valueStored]
  exact arranged diff left a b c _ slots

end Seeker.Join235
