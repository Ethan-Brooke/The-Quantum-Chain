/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_repeated_joint_history_preserves_the_original_service_the_task_and_the_whole_bill
title: All finite repetitions preserve the original service, full tasks, execution and the same six addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: All finite repetitions preserve the original service, full tasks, execution and the same six addresses. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_complete_receiver_retains_precisely_the_joint_number_on_the_repeated_histories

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

open APFOne.CornerScalar (state)

theorem costStage (n : ℕ) : charge (stage n) = otherKeys := by
  induction n with
  | zero => exact loadCost
  | succ n ih =>
    have h : charge (.single (writer hub)) = {extra hub} := by
      simp [writer,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,extra,pairKey]
    have j : charge fifthWay ⊆ otherKeys := branchCost true
    rw [stage,charge_append,ih,renew,charge_append,charge_append,h,lapCost.2]
    apply Finset.union_eq_left.mpr
    exact Finset.union_subset (Finset.union_subset j (Finset.singleton_subset_iff.mpr
      (by simp [otherKeys]))) (Finset.singleton_subset_iff.mpr includesH)

theorem costHistory (n : ℕ) (b : Bool) : charge (history n b) = otherKeys := by
  have sub : charge pairReads ⊆ otherKeys := by
    have h := preCost b
    rw [pre,charge_append] at h
    exact h ▸ Finset.subset_union_right
  rw [history,charge_append,costStage,passage,charge_append,charge_append,lapCost.1]
  exact Finset.union_eq_left.mpr (Finset.union_subset
    (Finset.union_subset (branchCost b) sub) (Finset.singleton_subset_iff.mpr
      (by simp [otherKeys])))

theorem allRuns {s : Bool} (e : Executes step Coupling.trial (launch s) s0) (n : ℕ) (b : Bool) :
    Executes step (history n b) (launch s) (finalRoom n) :=
  (executes_append step _ _ _ _).mpr ⟨_,stages e n,pass n b⟩

theorem repeated (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (n : ℕ) (b : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step (stage n) (launch s) (state (gain n) ready) ∧
    Executes step (branch b) (state (gain n) ready) (arriving n b) ∧
    Executes step pairReads (arriving n b) (arriving n b) ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (arriving n b) (state (gain n) (meet b)) ∧
    Executes step makeLap (arriving n b) (finalRoom n) ∧
    Executes step (history n b) (launch s) (finalRoom n) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (arriving n b) ∧ servedAt C hr p (finalRoom n)) ∧
    charge (history n b) = otherKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (history n b) = 6 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,history n b⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(history n b).append u⟩ ↔
      (∃ y, Executes step u (finalRoom n) y) ∧ calibration gTwo (otherKeys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  have x := allRuns c.1 n b
  obtain ⟨_,k,bill,ad,suf⟩ := paidOther C s _ _ x (costHistory n b)
  refine ⟨r,c,stages c.1 n,liftRun n _ (flight b),liftRun n _ (reads b),
    ?_,liftRun n _ (merge b),x,?_,k,bill,ad,suf⟩
  · let f : Fr gTwo afterOne := .grid _ (.tick2 (0,0))
    have t : Executes step (.single f) (flank b) (meet b) := ⟨_,onAxis b,rfl⟩
    obtain ⟨y,h,rfl⟩ := liftRun n _ t
    exact h
  · intro p h
    exact ⟨Set.mem_singleton _,(allThree C hr (CornerScalar.field (gain n) (field b)) p h).2.1,
      (allThree C hr (CornerScalar.field (gain n) (tickSecond 0 gathered)) p h).2.1⟩

theorem admissibleFutures (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Bool) (n m : ℕ) (b d : Bool) {g : Ctx} (w : Word Fr gTwo g) :
    (InClass C gTwo (launch s) ⟨g,(history n b).append w⟩ ↔
      InClass C gTwo (launch s) ⟨g,(history m d).append w⟩) := by
  have e := (exactOriginal C hc hr s).2.1.1
  have a := Seeker.Close124.fitsAfter C _ (allRuns e n b) w
  have z := Seeker.Close124.fitsAfter C _ (allRuns e m d) w
  rw [costHistory] at a z
  exact a.trans ((and_congr ((CornerScalar.word (gain n) (gainNE n) w common).trans
    (CornerScalar.word (gain m) (gainNE m) w common).symm) Iff.rfl).trans z.symm)

theorem weights (n : ℕ) :
    TurnRule3.weight (pairOf n true).1 = 8192 * (4^n : ℤ)^2 ∧
    TurnRule3.weight (pairOf n true).2 = 8192 * (4^n : ℤ)^2 ∧
    TurnRule3.weight (pairOf n false).1 = 0 ∧
    TurnRule3.weight (pairOf n false).2 = 32768 * (4^n : ℤ)^2 ∧
    ∀ b, TurnRule3.weight (value n b).1 = 32768 * (4^n : ℤ)^2 := by
  rw [(actualMembers n).1,(actualMembers n).2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold TurnRule3.weight
    dsimp
    ring
  · unfold TurnRule3.weight
    dsimp
    ring
  · rfl
  · unfold TurnRule3.weight
    dsimp
    ring
  · intro b
    rw [exactSum]
    unfold TurnRule3.weight
    dsimp
    ring

theorem noMemberWeight (n : ℕ) (readWeight : Room → ℤ) :
    ¬ ∀ b, readWeight (finalRoom n) = TurnRule3.weight (pairOf n b).1 ∨
      readWeight (finalRoom n) = TurnRule3.weight (pairOf n b).2 := by
  intro h
  have a := h true
  have c := h false
  obtain ⟨i,j,k,l,_⟩ := weights n
  rw [i,j] at a
  rw [k,l] at c
  have pos : 0 < (4^n : ℤ)^2 := by positivity
  omega

end Seeker.Shared202
