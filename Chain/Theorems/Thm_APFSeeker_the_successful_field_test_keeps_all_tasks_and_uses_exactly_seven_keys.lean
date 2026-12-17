/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_successful_field_test_keeps_all_tasks_and_uses_exactly_seven_keys
title: The charged test after the read costs one further key and succeeds on exactly one history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: The charged test after the read costs one further key and succeeds on exactly one history. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_after_reading_both_books_still_agree_but_a_new_making_runs_on_just_one_remaining_field

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

theorem priceSeven : calibration gTwo extended = 7 := by
  have v : (Sum.inl sideKey : Rec gTwo) ∉ otherKeys := by
    rw [otherKeys,Finset.mem_insert]
    exact fun h => h.elim (by decide) (noWay false (0,0) sideSpot false)
  have q := otherPrice.2.2
  change (otherKeys.card : NNReal) = 6 at q
  change ((insert (Sum.inl sideKey) otherKeys).card : NNReal) = 7
  rw [Finset.card_insert_of_notMem v,Nat.cast_add,q]
  norm_num

theorem inspectCost (b : Bool) : charge (inspect b) = extended := by
  have k : charge ask = {Sum.inl sideKey} := by
    simp [ask,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,sideKey]
  rw [inspect,charge_append,(bothCosts b).2,k,Finset.union_singleton]
  rfl

theorem lateCompare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    Executes step (inspect true) (launch s) sideEnd ∧
    (∀ p, src p → servedAt C hr p sideEnd) ∧
    (∀ ε, Seeker.Price086.bill86 ε (inspect true) = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,inspect true⟩ ↔ 7 ≤ cap C gTwo) ∧
    ¬ InClass C gTwo (launch s) ⟨gTwo,inspect false⟩ ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(inspect true).append u⟩ ↔
      (∃ y, Executes step u sideEnd y) ∧ calibration gTwo (extended ∪ charge u) ≤ cap C gTwo) := by
  have e := (exactOriginal C hc hr s).2.1.1
  have g : Executes step (inspect true) (launch s) sideEnd :=
    (executes_append step _ _ _ _).mpr ⟨readEnd true,(baseRuns true e).2,sideGuard.1⟩
  refine ⟨g,sideTasks C hr,?_,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (inspect true)) = _
    rw [inspectCost,priceSeven,mul_comm]
  · change ((∃ y, Executes step (inspect true) (launch s) y) ∧
      calibration gTwo (charge (inspect true)) ≤ _) ↔ _
    rw [inspectCost,priceSeven,and_iff_right ⟨_,g⟩]
  · intro fail
    obtain ⟨⟨y,q⟩,_⟩ := (Seeker.Close124.fitsAfter C _ (baseRuns false e).2 ask).mp fail
    exact sideGuard.2 y q
  · intro j u
    simpa only [inspectCost] using Seeker.Close124.fitsAfter C _ g u

end Seeker.Shared202
