/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_direct_home_test_reads_the_reached_joint_row_and_preserves_the_full_task_at_eight_keys
title: The direct home making and reread test the actual transmitted row with full service and eight keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The direct home making and reread test the actual transmitted row with full service and eight keys. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_admitted_continuation_distinguishes_exactly_the_two_joint_answers_on_the_original_trials
import Theorems.Thm_APFSeeker_the_home_test_reads_only_what_the_single_midpoint_entry_sends_for_every_joined_field

set_option autoImplicit false

namespace Seeker.Joint203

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

theorem makeLive (x : Room) (f : JField) (h : TwoWaysGrid.openFirstAt site true f) :
    Executes step direct (carry x f) (updated x homeKey (madeF true site true f)) := by
  have k : Function.update x.1.1 homeKey true homeKey = true := by rw [Function.update_self]
  let t := updated x homeKey (madeF true site true f)
  exact ⟨t,⟨h,rfl⟩,t,⟨k,rfl⟩,rfl⟩

theorem directGuard :
    Executes step direct (finish true) registered ∧
    ∀ z, ¬ Executes step direct (finish false) z := by
  constructor
  · exact makeLive book (pairF (shape true) live) ((fieldGuard true).mpr rfl)
  · rintro z ⟨_,⟨g,_⟩,_⟩
    exact Bool.false_ne_true ((fieldGuard false).mp g)

theorem eightCost (e b : Bool) :
    charge (queried e b) = eightKeys ∧ calibration gTwo eightKeys = 8 := by
  have d : charge direct = {Sum.inl homeKey} := by
    simp [direct,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,homeKey]
  constructor
  · rw [queried,charge_append,routeCost,d,Finset.union_singleton]
    rfl
  · have v : (Sum.inl homeKey : Rec gTwo) ∉ spent := by
      rw [spent,otherKeys,Finset.mem_insert,Finset.mem_insert]
      exact fun h => h.elim (by decide) (fun j => j.elim (by decide) (noWay true (0,0) site true))
    have q := price
    change (spent.card : NNReal) = 7 at q
    change ((insert (Sum.inl homeKey) spent).card : NNReal) = 8
    rw [Finset.card_insert_of_notMem v,Nat.cast_add,q]
    norm_num

theorem thirdUpdate (C : NNReal) (hr : Respects C) (p : V3) (h : src p)
    (z : Room) (r k j : TiedGrid.Rc) (F G H : JField)
    (e : ∀ v, src v →
      (updated (updated (updated (ServingMotion.finish z) r F) k G) j H).1.1 (pairKey v) = true) :
    servedAt C hr p (updated (updated (updated (ServingMotion.finish z) r F) k G) j H) :=
  (taskAndClass C hr (updated (updated (updated z r F) k G) j H) e H p h).1

theorem registeredTask (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    servedAt C hr p registered := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  have ok : ∀ v, src v → registered.1.1 (pairKey v) = true := by
    intro v w
    have ne : pairKey v ≠ homeKey := by intro eq; nomatch eq
    change Function.update book.1.1 homeKey true (pairKey v) = true
    rw [Function.update_of_ne ne]
    exact stillPaid v w
  exact thirdUpdate C hr p h z fifthKey key homeKey extraField (fun _ _ => zeroJ)
    (madeF true site true (finish true).1.2) ok

theorem directYes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s b : Bool) :
    Executes step (queried true b) (launch s) registered ∧
    (∀ p, src p → servedAt C hr p registered) ∧
    (∀ ε, Seeker.Price086.bill86 ε (queried true b) = 8 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,queried true b⟩ ↔ 8 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(queried true b).append w⟩ ↔
      (∃ y, Executes step w registered y) ∧ calibration gTwo (eightKeys ∪ charge w) ≤ cap C gTwo) := by
  have x := routeRun true b (exactOriginal C hc hr s).2.1.1
  have g : Executes step (queried true b) (launch s) registered :=
    (executes_append step _ _ _ _).mpr ⟨_,x,directGuard.1⟩
  obtain ⟨r,p⟩ := eightCost true b
  refine ⟨g,registeredTask C hr,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (queried true b)) = _
    rw [r,p,mul_comm]
  · change ((∃ y, Executes step (queried true b) (launch s) y) ∧
      calibration gTwo (charge (queried true b)) ≤ _) ↔ _
    rw [r,p,and_iff_right ⟨_,g⟩]
  · intro k w
    simpa only [r] using Seeker.Close124.fitsAfter C _ g w

theorem readsJoint (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s e b : Bool) :
    InClass C gTwo (launch s) ⟨gTwo,queried e b⟩ ↔
      sent (answer e b).1 ≠ blank ∧ 8 ≤ cap C gTwo := by
  rw [← directAnswer e b,fieldGuard]
  cases e
  · have h := routeRun false b (exactOriginal C hc hr s).2.1.1
    constructor
    · intro a
      obtain ⟨⟨y,u⟩,_⟩ := (Seeker.Close124.fitsAfter C _ h direct).mp a
      exact (directGuard.2 y u).elim
    · rintro ⟨a,_⟩; contradiction
  · rw [and_iff_right rfl]
    exact (directYes C hc hr s b).2.2.2.1

end Seeker.Joint203
