/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_both_first_pair_readings_support_a_nonconstant_common_test_but_only_one_retains_a_half_turn
title: Actual nonconstant tests with every first pair and the charged control for the missing outer pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: Actual nonconstant tests with every first pair and the charged control for the missing outer pair.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_complete_test_classes_and_the_regrouping_criterion_at_the_original_paid_cut

set_option autoImplicit false

namespace Seeker.Factor236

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
open Seeker.Join235

/-- Both recordings support the same nonconstant question, even if the
first pair may be chosen in all three ways. -/
theorem sameParity {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (m : Bool) :
    allThree hr x s w m evenTest ∧
    evenTest origin origin origin = true ∧ evenTest (spin origin) origin origin = false :=
  ⟨(triangleIff p m _).mpr (anyEven m),by decide,by decide⟩

/-- The task predicates at successful boundaries all say yes. They
cannot themselves be the required nonconstant reading at those cuts. -/
theorem taskOnly {C : NNReal} {hr : Respects C} {x s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr x v t) :
    ∀ j ∈ (alignTwo C hr site).carried,
      j.val (cls C s) = true ∧ j.val (cls C t) = true :=
  fun j hj => ⟨p.2.2.1.1 j hj,q.2.2.1.1 j hj⟩

theorem control {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) :
    let b := spin origin
    ∃ (v r u : Word Fr gTwo gTwo) (y z h : Room),
      paid C hr x (w.append v) y ∧ signAt y 0 = origin ∧ signAt y 1 = origin ∧
      paid C hr x (w.append r) z ∧ signAt z 0 = b ∧ signAt z 1 = b ∧
      (∀ m, paid C hr x ((w.append v).append (recorder m)) (finish m y) ∧
        paid C hr x ((w.append r).append (recorder m)) (finish m z)) ∧
      (∀ (k : Ctx) (a : Word Fr gTwo k),
        InClass C gTwo x ⟨k,((w.append v).append (recorder true)).append a⟩ ↔
        InClass C gTwo x ⟨k,((w.append r).append (recorder true)).append a⟩) ∧
      paid C hr x (((w.append r).append (recorder false)).append u) h ∧
      ¬ InClass C gTwo x ⟨gTwo,((w.append v).append (recorder false)).append u⟩ ∧
      charge (((w.append v).append (recorder false)).append u) = keys := by
  intro b
  obtain ⟨v,y,q,g,i,j⟩ := pairAfter p origin origin
  obtain ⟨r,z,n,f,o,t⟩ := pairAfter p b b
  have eq : onPair (result true) y = onPair (result true) z := by
    rw [onPair,onPair,i,j,o,t]
    exact (differenceStays origin origin).symm
  let T : Question := fun i j k => face (total i j k)
  have a := (paidSum p T).mpr ⟨face,fun _ _ _ => rfl⟩
  obtain ⟨u,k⟩ := a.2.1 origin
  have yes : ac T (signAt z 0) (signAt z 1) origin = true := by
    rw [o,t]
    change face (total (spin origin) origin (spin origin)) = true
    decide
  have no : ac T (signAt y 0) (signAt y 1) origin ≠ true := by
    rw [i,j]
    change face (total origin origin origin) ≠ true
    decide
  obtain ⟨h,paidYes⟩ := (k r z n f).2.2.2 yes
  exact ⟨v,r,u,y,z,h,q,i,j,n,o,t,fun m => ⟨recordPaid q m,recordPaid n m⟩,
    (paidFutures q n (g.trans f.symm) true).mpr eq,paidYes,
    fun e => no ((k v y q g).2.1.mp e),(k v y q g).2.2.1⟩

end Seeker.Factor236
