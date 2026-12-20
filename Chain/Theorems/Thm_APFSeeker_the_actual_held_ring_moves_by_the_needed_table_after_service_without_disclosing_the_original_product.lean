/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_actual_held_ring_moves_by_the_needed_table_after_service_without_disclosing_the_original_product
title: The actual later ring turn supplies the table but cannot recover both original product labels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The actual later ring turn supplies the table but cannot recover both original product labels. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fixed_word_that_reaches_the_original_occupant_also_runs_on_the_reflected_input_but_cannot_reach_it_there
import Theorems.Thm_APFSeeker_the_named_factors_have_one_quarter_turn_between_them_but_the_carrier_accepts_both_signs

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

open Seeker.RingTest (D J readD)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open APFPaper5.K1.SideAndRing (held)
open APFOccupant.AnyRings APFOccupant.RingWords

theorem actualTurn (k : Fin 2) (m : Contact.Memory) (h : held (context89 m k)) :
    readD (context89 (Knock132.afterMem k m) k) = J (readD (context89 m k)) := by
  rw [Knock132.contextAction,knockAtCtx,Function.update_self]
  obtain ⟨_,a,b⟩ := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h
  exact Prod.ext a b

theorem rawInj (a b : Bool) :
    FirstPairRecord.rawJoint a = FirstPairRecord.rawJoint b ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

/-- The comparison runs forward from the original writer. The reading is later than that writer. -/
theorem named241 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) (k : Fin 2) :
    let s := afterService89 named83
    let t := Knock132.after k s
    let x := readD (context89 s.2 k)
    let y := readD (context89 t.2 k)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (start i) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    Executes step serveThenSettle89 (start i) s ∧ Return.satisfies C hr s ∧
    held (context89 s.2 k) ∧ Executes step (Knock132.nativeWord k) s t ∧
    t.1 = s.1 ∧ held (context89 t.2 k) ∧ y = J x ∧
    (∀ b, pairOf (row x) (row y) = FirstPairRecord.rawJoint b ↔ decide (x.1 = x.2) = b) ∧
    reaches C hr (initial (pairOf (row x) (row y))) ∧
    history C hr (start i) (Knock132.wholeWord k) t keys 3 := by
  intro s t x y
  obtain ⟨owner,proto,id,_,_,_,_,keep,_,_,_,prep,ok,heldS,action,grid,heldT,_,_,_,
    run,_,met,_,price,_⟩ := Knock132.named C hc hr i k
  have turn : y = J x := actualTurn k s.2 (heldS k)
  have result : ∀ b, pairOf (row x) (row y) = FirstPairRecord.rawJoint b ↔
      decide (x.1 = x.2) = b := by
    intro b
    rw [turn,forward,rawInj]
  have yes : reaches C hr (start i) := by
    rw [← originalFactor]
    exact (matchingIff C hc hr i i).mpr rfl
  exact ⟨owner,proto,id,yes,keep,prep,ok,heldS k,action,grid,heldT k,turn,result,
    (allSigns C hc hr x y).mpr (Or.inl turn),run,met,price,
    Relative225.price C _ _ _ run _ price _ basic⟩

/-- On a common word the mark history cannot decode which original product was supplied. -/
theorem noUniformLabel {g : Ctx} (w : Word Fr gTwo g) (z : Bool → St g)
    (e : ∀ i, Executes step w (start i) (z i)) :
    ¬ ∃ f : APFMark.Words.St g.2 → Joint2,
      ∀ i, f (z i).2 = FirstPairRecord.rawJoint i := by
  rintro ⟨f,a⟩
  have memory : (z true).2 = (z false).2 := (First224.separate w (e true) (e false)).1 rfl
  have both := (a true).symm.trans ((congrArg f memory).trans (a false))
  exact (by decide : true ≠ false) ((rawInj _ _).mp both)

end Seeker.Source241
