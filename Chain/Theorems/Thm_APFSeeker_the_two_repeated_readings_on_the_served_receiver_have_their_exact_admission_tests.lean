/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_two_repeated_readings_on_the_served_receiver_have_their_exact_admission_tests
title: Equality of all paid futures for the two actual second writes is exactly equality of their four-way answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: Equality of all paid futures for the two actual second writes is exactly equality of their four-way answers.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_same_recorder_can_reuse_its_previous_answer_in_either_input_on_a_paid_history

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

theorem allNext {C : NNReal} {hr : Respects C} {x s : Room} {diff left : Bool}
    {a b c d i j : Signs} {v w : Word Fr gTwo gTwo} {y z : Room}
    (p : process hr x s diff left a b c v y) (q : process hr x s diff left d i j w z) :
    (∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(v.append (recorder diff)).append u⟩ ↔
      InClass C gTwo x ⟨k,(w.append (recorder diff)).append u⟩) ↔
      second diff left a b c = second diff left d i j := by
  rw [paidFutures p.2.1 q.2.1 (p.2.2.1.trans q.2.2.1.symm),
    arranged diff left a b c y p.2.2.2.1,arranged diff left d i j z q.2.2.2.1]

theorem testSecond {C : NNReal} {hr : Respects C} {x s : Room} {diff left : Bool}
    {a b c : Signs} {v : Word Fr gTwo gTwo} {y : Room}
    (p : process hr x s diff left a b c v y) :
    (InClass C gTwo x ⟨gTwo,offered v diff⟩ ↔ 0 ≤ (second diff left a b c).im) ∧
    charge (offered v diff) = keys ∧
    (0 ≤ (second diff left a b c).im → paid C hr x (offered v diff) (readAt (finish diff y))) := by
  have k := checkAt p.2.1 diff
  rw [arranged diff left a b c y p.2.2.2.1] at k
  exact k

/-- The tie condition has an exact operational test on these two recorders.
Each quantified family of four histories is inhabited by realize. -/
theorem physicalTies {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (m : Bool) :
    regroup (result m) unpack ↔
    ∀ (a b c d i j : Signs) (v₁ v₂ w₁ w₂ : Word Fr gTwo gTwo) (t₁ t₂ z₁ z₂ : Room),
    process hr x s m true a b c v₁ t₁ → process hr x s m true d i j v₂ t₂ →
    process hr x s m false b c a w₁ z₁ → process hr x s m false i j d w₂ z₂ →
    (∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(v₁.append (recorder m)).append u⟩ ↔
      InClass C gTwo x ⟨k,(v₂.append (recorder m)).append u⟩) →
    ∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(w₁.append (recorder m)).append u⟩ ↔
      InClass C gTwo x ⟨k,(w₂.append (recorder m)).append u⟩ := by
  constructor
  · intro g a b c d i j _ _ _ _ _ _ _ _ l n r t eq
    exact (allNext r t).mpr (g a b c d i j ((allNext l n).mp eq))
  · intro g a b c d i j eq
    obtain ⟨_,_,l⟩ := realize p m true a b c
    obtain ⟨_,_,n⟩ := realize p m true d i j
    obtain ⟨_,_,r⟩ := realize p m false b c a
    obtain ⟨_,_,t⟩ := realize p m false i j d
    exact (allNext r t).mp (g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l n r t ((allNext l n).mpr eq))

end Seeker.Join235
