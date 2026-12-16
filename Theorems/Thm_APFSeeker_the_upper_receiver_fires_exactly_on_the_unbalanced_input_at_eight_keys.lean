/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_upper_receiver_fires_exactly_on_the_unbalanced_input_at_eight_keys
title: A fresh native upper record is made and read exactly when the two incoming contributions fail to cancel and eight keys fit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: A fresh native upper record is made and read exactly when the two incoming contributions fail to cancel and eight keys fit. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_aligned_service_and_three_full_tasks_survive_the_fixed_first_way_experiment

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

theorem offBefore (b : Option Bool) : (arrival b).1.1 topKey = false := by
  change Function.update (Function.update s3.1.1 fifthKey true) startKey true topKey = false
  rw [Function.update_of_ne (show topKey ≠ startKey by decide),
      Function.update_of_ne (show topKey ≠ fifthKey by decide)]
  change Function.update (Function.update (Function.update s0.1.1 (pairKey hub) true)
    (pairKey north) true) (pairKey hub) true topKey = false
  have h (p : V3) : topKey ≠ pairKey p := by intro a; nomatch a
  rw [Function.update_of_ne (h hub),Function.update_of_ne (h north),Function.update_of_ne (h hub)]
  change decide (topKey = pairKey site) = false
  exact decide_eq_false (h site)

theorem onAfter : upperEnd.1.1 topKey = true := by
  change Function.update source.1.1 topKey true topKey = true
  exact Function.update_self ..

theorem thirdUpdate (C : NNReal) (hr : Respects C) (p : V3) (h : src p)
    (z : Room) (r j k : TiedGrid.Rc) (F G L : JField)
    (e : ∀ v, src v →
      (updated (updated (updated (ServingMotion.finish z) r F) j G) k L).1.1 (pairKey v) = true) :
    servedAt C hr p (updated (updated (updated (ServingMotion.finish z) r F) j G) k L) := by
  exact secondUpdate C hr p h (updated z r F) j k G L e

theorem upperTasks (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    servedAt C hr p upperEnd := by
  have e (q : V3) (m : src q) : upperEnd.1.1 (pairKey q) = true := by
    have n : pairKey q ≠ topKey := by intro a; nomatch a
    change Function.update source.1.1 topKey true (pairKey q) = true
    rw [Function.update_of_ne n,pairPaid q m]
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact thirdUpdate C hr p h z fifthKey startKey topKey extraField started
    (sideWave top true (wave none)) e

theorem executeTop : Executes step upper (arrival none) upperEnd := by
  have k := (testIff none).mpr rfl
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨k,rfl⟩,_,⟨onAfter,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem requiresSignal (x y : Room) (g : Executes step upper x y) :
    TwoWaysGrid.openSecondAt top true (two x.1.2) := by
  let t : St atTwo := ((x.1.1,two x.1.2),x.2)
  have a : Executes step short x t := ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  obtain ⟨v,e,f⟩ := (executes_append step short _ _ _).mp g
  have eq := (Seeker.Pair083.reached83 _ e).symm.trans (Seeker.Pair083.reached83 _ a)
  subst v
  obtain ⟨_,⟨run,_⟩,_⟩ := f
  exact run

theorem guard (b : Option Bool) : (∃ y, Executes step upper (arrival b) y) ↔
    (fromO (wave b)).1.2 + (fromN (wave b)).1.1 ≠ 0 := by
  rw [← fromInputs]
  constructor
  · rintro ⟨y,h⟩
    exact requiresSignal (arrival b) y h
  · intro h
    have g := (testIff b).mp h
    subst b
    exact ⟨_,executeTop⟩

theorem upperIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,upWord b⟩ ↔
    (fromO (wave b)).1.2 + (fromN (wave b)).1.1 ≠ 0 ∧ 8 ≤ cap C gTwo := by
  have a := arrivalRun b (exactOriginal C hc hr s).2.1.1
  have u := (lastCost b).2
  rw [upWord,charge_append] at u
  rw [upWord,Seeker.Close124.fitsAfter C _ a,guard,u,counts.2]

theorem positive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    (arrival none).1.1 topKey = false ∧ upperEnd.1.1 topKey = true ∧
    Executes step (upWord none) (launch s) upperEnd ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (arrival none) ∧ servedAt C hr p upperEnd) ∧
    charge (upWord none) = eightKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (upWord none) = 8 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,upWord none⟩ ↔ 8 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(upWord none).append w⟩ ↔
      (∃ y, Executes step w upperEnd y) ∧ calibration gTwo (eightKeys ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  have a : Executes step (upWord none) (launch s) upperEnd :=
    (executes_append step _ _ _ _).mpr ⟨_,arrivalRun none c.1,executeTop⟩
  have cost := (lastCost none).2
  refine ⟨r,c,offBefore _,onAfter,a,?_,cost,?_,?_,?_⟩
  · intro p h
    exact ⟨Set.mem_singleton _,onSource C hr p h _,upperTasks C hr p h⟩
  · intro ε
    change ε * calibration gTwo (charge (upWord none)) = _
    rw [cost,counts.2,mul_comm]
  · change ((∃ y, Executes step (upWord none) (launch s) y) ∧
      calibration gTwo (charge (upWord none)) ≤ _) ↔ _
    rw [cost,counts.2,and_iff_right ⟨_,a⟩]
  · intro k w
    simpa only [cost] using Seeker.Close124.fitsAfter C _ a w

end Seeker.Fixed204
