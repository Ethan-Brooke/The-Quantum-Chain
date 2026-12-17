/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_the_diagonal_turn_and_its_control_answer_the_same_actual_check_differently_at_the_original_price
title: After the same two local turns one existing positive test separates the fixed recorders on a reached equal input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: After the same two local turns one existing positive test separates the fixed recorders on a reached equal input.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_both_product_readings_pass_the_same_separate_sign_and_loss_tests
import Theorems.Thm_APFSeeker_the_original_receiver_can_keep_either_product_with_one_fixed_wire_at_the_same_charge

set_option autoImplicit false

namespace Seeker.Hand234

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

open APFSib.JointSheets Seeker.Sheet222

theorem bothPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) : paid C hr x (w.append both) (together s) := by
  unfold both
  rw [← Word.append_assoc]
  exact turnPaid (turnPaid p 0) 1

theorem bothSigns {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    signAt (together s) 0 = spin (signAt s 0) ∧ signAt (together s) 1 = spin (signAt s 1) := by
  unfold together
  rw [signOther _ 1 0 (by decide),signTurn _ p.2.2.1.2.2 0,
    signTurn _ (turnPaid p 0).2.2.1.2.2 1,signOther _ 0 1 (by decide)]
  exact ⟨rfl,rfl⟩

theorem readsImag (diff : Bool) (s : Room) :
    payYes (finish diff s) ↔ 0 ≤ (onPair (result diff) s).im := by
  have h := (layout _ _ (forms none (view diff s)).2).1
  change context89 (finish diff s).2 0 = APFOccupant.HeldRing.H3 at h
  rw [← valueStored,payYes,reading,joint,parts,parts,h]
  change (0 : ℤ) ≤ 1 * _ + 1 * _ ↔ (0 : ℤ) ≤ 1 * _ + 1 * _
  rw [add_comm]

theorem checkAt {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff : Bool) :
    (InClass C gTwo x ⟨gTwo,(w.append (recorder diff)).append probe⟩ ↔
      0 ≤ (onPair (result diff) s).im) ∧
    charge ((w.append (recorder diff)).append probe) = keys ∧
    (0 ≤ (onPair (result diff) s).im →
      paid C hr x ((w.append (recorder diff)).append probe) (readAt (finish diff s))) := by
  have a := recordPaid p diff
  exact ⟨(permission a).1.trans (readsImag diff s),(permission a).2,
    fun yes => readPaid a ((readsImag diff s).mpr yes)⟩

theorem comparison {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (diff : Bool) :
    paid C hr x ((w.append (recorder diff)).append probe) (readAt (finish diff s)) ∧
    paid C hr x (w.append both) (together s) ∧
    paid C hr x ((w.append both).append (recorder diff)) (finish diff (together s)) ∧
    (InClass C gTwo x ⟨gTwo,((w.append both).append (recorder diff)).append probe⟩ ↔
      diff = true) ∧
    charge (((w.append both).append (recorder diff)).append probe) = keys ∧
    (diff = true → paid C hr x (((w.append both).append (recorder diff)).append probe)
      (readAt (finish diff (together s)))) := by
  have ok : 0 ≤ (onPair (result diff) s).im := by
    rw [onPair,l,r]
    cases diff <;> decide
  have test : 0 ≤ (onPair (result diff) (together s)).im ↔ diff = true := by
    rw [onPair,(bothSigns p).1,(bothSigns p).2,l,r]
    cases diff <;> decide
  have q := bothPaid p
  obtain ⟨f,g,h⟩ := checkAt q diff
  exact ⟨(checkAt p diff).2.2 ok,q,recordPaid q diff,f.trans test,g,fun e => h (test.mpr e)⟩

end Seeker.Hand234
