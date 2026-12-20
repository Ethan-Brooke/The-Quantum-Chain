/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_entire_two_way_tube_return_keeps_the_original_three_addresses
title: The early pair write reuses the original key and every continuation keeps its full prefix bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: The early pair write reuses the original key and every continuation keeps its full prefix bill. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonTubeReturnFromBothProducts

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

theorem charges :
    charge prepare = {Sum.inl (pairKey site)} ∧
    charge sameWord.val.2 = keys ∧ charge whole = keys := by
  have prep : charge prepare = {Sum.inl (pairKey site)} := by
    simp [prepare,six,firstThree,Word.append,charge,writer,keptByFragments,keptFrag,
      TiedGrid.kf,inlE,pairKey]
  have paid : charge sameWord.val.2 = keys := Coupling.cost.2.1
  refine ⟨prep,paid,?_⟩
  rw [whole,charge_append,prep,paid,Finset.singleton_union]
  apply Finset.insert_eq_of_mem
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [pairKey,inlE]

theorem price : calibration gTwo (charge whole) = 3 ∧
    (∀ ε, bill86 ε whole = 3 * ε) ∧ (∀ ε, bill86 ε sameWord.val.2 = 3 * ε) := by
  have three : calibration gTwo keys = 3 := ServingMotion.exact_bill site
  refine ⟨?_,?_,?_⟩
  · rw [charges.2.2,three]
  · intro ε
    change ε * calibration gTwo (charge whole) = _
    rw [charges.2.2,three,mul_comm]
  · intro ε
    change ε * calibration gTwo (charge sameWord.val.2) = _
    rw [charges.2.1,three,mul_comm]

theorem unique {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y z : StQ h}
    (a : Executes stepQO w x y) (b : Executes stepQO w x z) : y = z := by
  induction w with
  | nil => exact a.symm.trans b
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := a
    obtain ⟨_,⟨_,rfl⟩,b⟩ := b
    exact ih a b

theorem account (C : NNReal) (hc : 1 ≤ C) (w : Word Fr gTwo gTwo) {x z : StQ gTwo}
    (go : Executes stepQO w x z) (paid : charge w = keys) :
    InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    ∀ {h : Ctx} (v : Word Fr gTwo h),
      InClassQO C gTwo x ⟨h,w.append v⟩ ↔
      (∃ y, Executes stepQO v z y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  refine ⟨⟨⟨_,go⟩,?_⟩,?_⟩
  · change calibration gTwo (charge w) ≤ _
    rw [paid]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro h v
    change ((∃ y, Executes stepQO (w.append v) x y) ∧
      calibration gTwo (charge (w.append v)) ≤ _) ↔ _
    rw [charge_append,paid]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨y,e⟩
      obtain ⟨u,a,b⟩ := (executes_append stepQO w v x y).mp e
      exact ⟨y,unique w a go ▸ b⟩
    · rintro ⟨y,e⟩
      exact ⟨y,(executes_append stepQO w v x y).mpr ⟨_,go,e⟩⟩

end Seeker.Return227
