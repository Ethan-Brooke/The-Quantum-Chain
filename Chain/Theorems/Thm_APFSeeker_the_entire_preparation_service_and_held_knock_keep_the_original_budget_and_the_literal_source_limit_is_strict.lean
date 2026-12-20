/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_entire_preparation_service_and_held_knock_keep_the_original_budget_and_the_literal_source_limit_is_strict
title: The actual prefix and knock retain the entire three-key service bill and the literal limit stops at the quotient
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The actual prefix and knock retain the entire three-key service bill and the literal limit stops at the quotient. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_held_ring_moves_by_the_needed_table_after_service_without_disclosing_the_original_product
import Theorems.Thm_APFSeeker_a_native_history_delivering_a_literal_blank_book_product_already_has_that_field_up_to_one_common_phase

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

theorem blankPrice (x : Room) (w : Word Fr gTwo gTwo) (i : Bool)
    (e : Executes step w x (start i)) : charge w ⊆ keys := by
  intro r used
  cases r with
  | inl k =>
    have lit := (First224.bookLaw w e k).mpr (Or.inr used)
    exact (Bool.false_ne_true lit).elim
  | inr i =>
    rw [keys,ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- Include the whole preparation in the launch, service, knock and future budget. -/
theorem withPreparation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (x : Room) (w : Word Fr gTwo gTwo) (i : Bool) (k : Fin 2)
    (e : Executes step w x (start i)) :
    let t := Knock132.after k (Domain089.afterService89 named83)
    orbit i i x.1.2 ∧ charge w ⊆ keys ∧
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (start i) ∧
    history C hr x (w.append Coupling.trial) (flatFinish named83) keys 3 ∧
    InClass C gTwo x ⟨gTwo,w.append (Knock132.wholeWord k)⟩ ∧
    history C hr x (w.append (Knock132.wholeWord k)) t keys 3 := by
  intro t
  have cost := blankPrice _ _ _ e
  have phase : orbit i i x.1.2 := by
    rw [← originalFactor] at e
    exact traceBack _ _ _ e (fun _ => rfl) (literal i i)
  obtain ⟨member,proto,id,hit,_,_,_,_,_,_,_,_,_,_,complete⟩ := named241 C hc hr i k
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := named240 C hc hr i
  have extendPaid (u : Word Fr gTwo gTwo) (y : Room) (p : history C hr (start i) u y keys 3) :
      history C hr x (w.append u) y keys 3 := by
    have ex := (executes_append step w u x y).mpr ⟨_,e,p.1⟩
    have spent : charge (w.append u) = keys := by
      rw [charge_append,p.2.2.1,Finset.union_eq_right.mpr cost]
    exact ⟨ex,p.2.1,spent,Relative225.price C _ _ _ ex _ spent _ basic⟩
  have total := extendPaid _ t complete
  exact ⟨phase,cost,member,proto,id,hit,extendPaid _ _ h,total.2.2.2.2.1.mpr (capacity C hc),total⟩

/-- The literal-launch obstruction cannot be transferred just by quotienting the initial field. -/
theorem scaleBoundary (C : NNReal) (i : Bool) :
    let s := CornerScalar.state (2,0) (start i)
    Return.cls C s = Return.cls C (start i) ∧ ¬ orbit i i s.1.2 := by
  intro s
  refine ⟨CornerScalar.physical C (2,0) (by decide) _,?_⟩
  intro h
  have u := (shape h).1
  change unitPhase (CornerScalar.joint (2,0)
    (onlyAtJ site site (FirstPairRecord.rawJoint i) site site)).1.r
    (CornerScalar.joint (2,0) (onlyAtJ site site (FirstPairRecord.rawJoint i) site site)).1.x at u
  cases i <;> simp [unitPhase,onlyAtJ,FirstPairRecord.rawJoint,CornerScalar.joint,
    CornerScalar.num,TwoWays.pairOf,TwoWays.cmul] at u

end Seeker.Source241
