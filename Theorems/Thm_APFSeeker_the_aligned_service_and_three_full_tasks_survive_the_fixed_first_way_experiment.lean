/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_aligned_service_and_three_full_tasks_survive_the_fixed_first_way_experiment
title: Each second way arrival and lower ending keeps the original service and three full tasks at seven keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Each second way arrival and lower ending keeps the original service and three full tasks at seven keys. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_opposite_making_erases_the_individual_split_on_the_two_balanced_routes
import Theorems.Thm_APFSeeker_all_three_second_way_arrivals_have_the_same_whole_cost_and_the_upper_test_adds_one_key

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

theorem onSource (C : NNReal) (hr : Respects C) (p : V3) (h : src p) (F : JField) :
    servedAt C hr p (carry source F) := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact secondUpdate C hr p h z fifthKey startKey extraField F pairPaid

theorem priceSeven (C : NNReal) (s : Bool) {w : Word Fr gTwo gTwo} {x : Room}
    (g : Executes step w (launch s) x) (h : charge w = sevenKeys) :
    (∀ ε, Seeker.Price086.bill86 ε w = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,w⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,w.append u⟩ ↔
      (∃ y, Executes step u x y) ∧ calibration gTwo (sevenKeys ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [h,counts.1,mul_comm]
  · change ((∃ y, Executes step w (launch s) y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [h,counts.1,and_iff_right ⟨_,g⟩]
  · intro k u
    simpa only [h] using Seeker.Close124.fitsAfter C _ g u

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step reload (launch s) ready ∧ Executes step send ready source ∧
    Executes step (between b) source (arrival b) ∧
    Executes step pairReads (arrival b) (arrival b) ∧
    Executes step (whole b) (launch s) (arrival b) ∧
    Executes step (downWord b) (launch s) (lowerEnd b) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p source ∧ servedAt C hr p (arrival b) ∧ servedAt C hr p (lowerEnd b)) ∧
    charge (whole b) = sevenKeys ∧ charge (downWord b) = sevenKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (whole b) = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,whole b⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(whole b).append w⟩ ↔
      (∃ y, Executes step w (arrival b) y) ∧ calibration gTwo (sevenKeys ∪ charge w) ≤ cap C gTwo) ∧
    (∀ ε, Seeker.Price086.bill86 ε (downWord b) = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,downWord b⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(downWord b).append w⟩ ↔
      (∃ y, Executes step w (lowerEnd b) y) ∧ calibration gTwo (sevenKeys ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  have a := arrivalRun b c.1
  have d : Executes step (downWord b) (launch s) (lowerEnd b) :=
    (executes_append step _ _ _ _).mpr ⟨_,a,lowerRun b⟩
  obtain ⟨k,l,m⟩ := priceSeven C s a (allCost b)
  refine ⟨r,c,initial c.1,startedRun,betweenRun b,repeatBoth b,a,d,?_,allCost b,(lastCost b).1,
    k,l,m,priceSeven C s d (lastCost b).1⟩
  intro p h
  exact ⟨Set.mem_singleton _,onSource C hr p h started,onSource C hr p h _,onSource C hr p h _⟩

end Seeker.Fixed204
