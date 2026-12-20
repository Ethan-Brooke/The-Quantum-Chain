/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_every_two_stage_test_explicitly_extends_the_same_executed_word
title: Both repeated comparison orders extend an arbitrary paid prefix without restarting the receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: Both repeated comparison orders extend an arbitrary paid prefix without restarting the receiver.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_joint_turn_test_and_the_two_reuse_orders_start_at_the_unchanged_original_service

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

/-- Set slot zero to b, interchange interiors, then set slot zero to a.
This keeps the service prefix visible as syntax, including in the statement. -/
theorem pairAfter {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (a b : Signs) :
    ∃ (u : Word Fr gTwo gTwo) (y : Room), paid C hr x (w.append u) y ∧
      y.1 = s.1 ∧ signAt y 0 = a ∧ signAt y 1 = b := by
  obtain ⟨v,t,q,g,l,_⟩ := reload p b
  obtain ⟨u,y,r,h,i,j⟩ := reload (exchangePaid q) a
  refine ⟨(v.append exchange).append u,y,?_,h.trans g,i,?_⟩
  · rw [← Word.append_assoc,← Word.append_assoc]
    exact r
  · rw [j,signAt,(swapAt t).2]
    exact l

theorem afterPrefix {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff left : Bool) (a b c : Signs) :
    ∃ (m : Word Fr gTwo gTwo) (t : Room), process hr x s diff left a b c (w.append m) t := by
  obtain ⟨v,y,q,g,h,k⟩ := pairAfter p a b
  obtain ⟨g1,_,answer⟩ := outgoing diff y
  rw [h,k] at answer
  have m := recordPaid q diff
  obtain ⟨u,z,n,d,t,r⟩ := reload m c
  obtain ⟨j,g2,slots⟩ := feedPaid n left
  rw [t,r,answer] at slots
  refine ⟨((v.append (recorder diff)).append u).append
    (if left then exchange else .nil gTwo),feed left z,?_⟩
  rw [← Word.append_assoc,← Word.append_assoc,← Word.append_assoc]
  refine ⟨⟨w.append v,u,y,z,q,g,h,k,m,answer,rfl,n,t,r,rfl⟩,
    j,g2.trans (d.trans (g1.trans g)),slots,recordPaid j diff,?_⟩
  rw [valueStored]
  exact arranged diff left a b c _ slots

end Seeker.Join235
