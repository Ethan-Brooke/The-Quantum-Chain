/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_an_earlier_positive_test_identifies_the_balanced_routes_before_the_lower_making
title: A separate northern making and read checks which balanced split arrived before the common lower projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: A separate northern making and read checks which balanced split arrived before the common lower projection. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_upper_receiver_fires_exactly_on_the_unbalanced_input_at_eight_keys
import Definitions.Def_APFSeeker_TheEarlierReadingOfTheNorthernInput

set_option autoImplicit false

namespace Seeker.Fixed204

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

theorem northSignal (b : Option Bool) :
    TwoWaysGrid.openSecondAt north true (wave b) ↔ b ≠ some false := by
  have e : TwoWays.secondOpen true (wave b hub north) ↔ b ≠ some false := by
    unfold TwoWays.secondOpen MarkWorld.SideOpen
    rcases b with _|(_|_) <;> decide +kernel
  constructor
  · rintro ⟨p,h⟩
    by_cases a : p = hub
    · subst p; exact e.mp h
    rw [offHub b a] at h
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h
  · exact fun h => ⟨hub,e.mpr h⟩

theorem readN (b : Option Bool) (h : b ≠ some false) :
    Executes step inspectN (arrival b) (keptN b) := by
  have bit : Function.update source.1.1 inputKey true inputKey = true := Function.update_self ..
  exact ⟨_,⟨(northSignal b).mpr h,rfl⟩,_,⟨bit,rfl⟩,rfl⟩

theorem requiredN (b : Option Bool) :
    (∃ y, Executes step inspectN (arrival b) y) ↔ b ≠ some false := by
  constructor
  · rintro ⟨_,_,⟨run,_⟩,_⟩
    exact (northSignal b).mp run
  · exact fun h => ⟨_,readN b h⟩

theorem inputCost (b : Option Bool) :
    charge (checkedN b) = inputKeys ∧ calibration gTwo inputKeys = 8 := by
  have k : charge inspectN = {Sum.inl inputKey} := by
    simp [inspectN,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,inputKey]
  have t : (Sum.inl inputKey : Rec gTwo) ∉ sevenKeys := by
    rw [sevenKeys,Finset.mem_insert,otherKeys,Finset.mem_insert]
    exact fun h => h.elim (by decide) (fun a => a.elim (by decide) (noWay false (0,0) north true))
  rw [checkedN,charge_append,allCost,k,Finset.union_singleton]
  refine ⟨rfl,?_⟩
  have u : (sevenKeys.card : NNReal) = 7 := counts.1
  change ((insert (Sum.inl inputKey) sevenKeys).card : NNReal) = 8
  rw [Finset.card_insert_of_notMem t,Nat.cast_add,u]
  norm_num

theorem inputIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,checkedN b⟩ ↔ b ≠ some false ∧ 8 ≤ cap C gTwo := by
  have a := arrivalRun b (exactOriginal C hc hr s).2.1.1
  obtain ⟨u,q⟩ := inputCost b
  rw [checkedN,charge_append] at u
  rw [checkedN,Seeker.Close124.fitsAfter C _ a,requiredN,u,q]

theorem keepInput (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool)
    (b : Option Bool) (h : b ≠ some false) :
    Executes step (checkedN b) (launch s) (keptN b) ∧
    (∀ p, src p → servedAt C hr p (keptN b)) ∧
    (∀ ε, Seeker.Price086.bill86 ε (checkedN b) = 8 * ε) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(checkedN b).append w⟩ ↔
      (∃ y, Executes step w (keptN b) y) ∧ calibration gTwo (inputKeys ∪ charge w) ≤ cap C gTwo) := by
  have a : Executes step (checkedN b) (launch s) (keptN b) :=
    (executes_append step _ _ _ _).mpr ⟨_,arrivalRun b (exactOriginal C hc hr s).2.1.1,readN b h⟩
  obtain ⟨u,q⟩ := inputCost b
  refine ⟨a,?_,?_,?_⟩
  · intro p r
    have e (t : V3) (m : src t) : (keptN b).1.1 (pairKey t) = true := by
      have n : pairKey t ≠ inputKey := by intro v; nomatch v
      change Function.update source.1.1 inputKey true (pairKey t) = true
      rw [Function.update_of_ne n,pairPaid t m]
    let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
    exact thirdUpdate C hr p r z fifthKey startKey inputKey extraField started
      (madeF false north true (wave b)) e
  · intro ε
    change ε * calibration gTwo (charge (checkedN b)) = _
    rw [u,q,mul_comm]
  · intro k w
    simpa only [u] using Seeker.Close124.fitsAfter C _ a w

end Seeker.Fixed204
