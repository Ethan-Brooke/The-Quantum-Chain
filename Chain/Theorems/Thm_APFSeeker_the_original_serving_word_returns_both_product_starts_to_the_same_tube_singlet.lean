/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_original_serving_word_returns_both_product_starts_to_the_same_tube_singlet
title: Both product inputs reach the same linked singlet and complete the original service at three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: Both product inputs reach the same linked singlet and complete the original service at three keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_joint_class_and_all_carried_questions_hold_at_the_linked_return
import Theorems.Thm_APFSeeker_the_entire_two_way_tube_return_keeps_the_original_three_addresses

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

open APFOne.TurnWriter (pairKey)
open Seeker.Derivation (met family qJoint)
open Seeker.Return (satisfies cls)

theorem keeper (m : Memory) :
    stepQO gTwo gTwo (writer site) (seat T (before m)) (seat T (written m)) ∧
    Executes stepQO (pKeepTwo site).val.2 (seat T (written m)) (seat T (finish m)) := by
  have paid : (written m).1.1 (pairKey site) = true := by
    change decide (pairKey site = pairKey site) = true
    exact decide_eq_true rfl
  exact ⟨⟨(lastMake m).1,congrArg (seat T) (lastMake m).2⟩,
    _,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem served (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) : Tube038.serveT C hr hq T (loaded m) := by
  have done : ClosureTest.finishAt T (loaded m) = finish m :=
    congrArg ServingMotion.finish (lastMake m).2.symm
  have out := questions C hc hr hq m
  unfold Tube038.serveT
  rw [done]
  refine ⟨original m,?_,out.2.2⟩
  rw [← (show written m = act (writer site) (cutQ T (loaded m)) from (lastMake m).2)]
  exact out.1

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) :
    let m := named83
    let z := seat T (finish m)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord.val = ⟨gTwo,trial⟩ ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ b, stepQO gTwo gTwo (writer site) (initial b m) (seat T (occTwo site)) ∧
      Executes stepQO prepare (initial b m) (seat T (loaded m))) ∧
    Executes stepQO motion (seat T (loaded m)) (seat T (before m)) ∧
    (before m).1.2 site site = CornerScalar.joint (-8,8) singlet ∧
    (before m).1.2 site site ≠ zeroJ ∧
    stepQO gTwo gTwo (writer site) (seat T (before m)) (seat T (written m)) ∧
    (written m).1.2 = CornerScalar.field (-8,8) (tiedAt site) ∧
    cls C (written m) = (alignTwo C hr site).carrier ∧
    Executes stepQO (pKeepTwo site).val.2 (seat T (written m)) z ∧
    WriterBoundary.ServesAt C hr (before m) (written m) ∧
    satisfies C hr (finish m) ∧ met C hr hq z ∧
    Executes stepQO sameWord.val.2 (seat T (loaded m)) z ∧
    InClassQO C gTwo (seat T (loaded m)) sameWord.val ∧
    charge prepare = {Sum.inl (pairKey site)} ∧ charge sameWord.val.2 = keys ∧
    charge whole = keys ∧ (∀ ε, bill86 ε whole = 3 * ε) ∧
    ∀ b, Executes stepQO whole (initial b m) z ∧
      InClassQO C gTwo (initial b m) ⟨gTwo,whole⟩ ∧
      ∀ {h : Ctx} (v : Word Fr gTwo h),
        InClassQO C gTwo (initial b m) ⟨h,whole.append v⟩ ↔
        (∃ y, Executes stepQO v z y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro m z
  have tasks := questions C hc hr hq m
  have home : (before m).1.2 site site = recovered := atHome
  exact ⟨Set.mem_singleton _,rfl,(Derivation.exactTask C hr).1,sameFamily C hr hq,
    fun b => ⟨early b m,runFirst b m⟩,runSecond m,home,ne_of_eq_of_ne home live.2.1,
    (keeper m).1,rfl,(carrier C m).1,(keeper m).2,tasks.1,tasks.2.1,tasks.2.2,
    original m,(account C hc _ (original m) charges.2.1).1,charges.1,charges.2.1,
    charges.2.2,price.2.1,fun b => ⟨run b m,account C hc _ (run b m) charges.2.2⟩⟩

end Seeker.Return227
