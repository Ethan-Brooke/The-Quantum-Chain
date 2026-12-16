/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_equal_midpoint_pair_retains_an_actual_read_of_the_difference_and_the_whole_cost
title: Both complete six-key histories preserve the original tasks and a native read distinguishes the equal midpoint cases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Both complete six-key histories preserve the original tasks and a native read distinguishes the equal midpoint cases. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_executed_preparations_give_the_same_midpoint_with_different_relay_members

set_option autoImplicit false

namespace Seeker.Flanks201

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
open Seeker.Clock200

theorem fifthEntry (p : V3) (h : src p) : other.1.1 (pairKey p) = true := by
  have ne : pairKey p ≠ fifthKey := by intro he; nomatch he
  change Function.update s3.1.1 fifthKey true (pairKey p) = true
  rw [Function.update_of_ne ne]
  exact entries p h

theorem fifthService (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p other ∧ servedAt C hr p otherEnd ∧
    Seeker.Return.cls C other ≠ (alignTwo C hr p).carrier ∧
    Seeker.Return.cls C otherEnd ≠ (alignTwo C hr p).carrier := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact ⟨Set.mem_singleton _,afterMake C hr p h z fifthKey extraField fifthEntry⟩

theorem fifthReads : Executes step pairReads other other := by
  have one (p : V3) (h : src p) : Executes step (checkAt p) other other :=
    ⟨other,⟨fifthEntry p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨other,one site (Or.inl rfl),one north (Or.inr (Or.inl rfl))⟩

theorem realDifference :
    Executes step verifyFifth other otherEnd ∧
    (∀ y, ¬ Executes step (readLap true true) other y) ∧
    Executes step (readLap true true) (waiting true true) (finished true true) := by
  have k : other.1.1 fifthKey = true := by
    change Function.update s3.1.1 fifthKey true fifthKey = true
    exact Function.update_self ..
  refine ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨k,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,?_,
    (reply _ _ _ _ _).mpr ⟨⟨rfl,rfl⟩,rfl⟩⟩
  intro y h
  have p := ((query _ _ _ _).mp h).1
  change Function.update s3.1.1 fifthKey true (addr true true) = true at p
  rw [Function.update_of_ne (by decide : addr true true ≠ fifthKey),blank] at p
  contradiction

theorem otherPrice :
    charge extraPath = otherKeys ∧ charge otherWord = otherKeys ∧
    calibration gTwo otherKeys = 6 := by
  have old := atCutCost
  rw [untilCut,charge_append,charge_append,free.2.2.1,Finset.union_empty,pathPrice] at old
  have sub := Finset.union_eq_left.mp old
  have s : charge fifthWay = {Sum.inl fifthKey} := by
    simp [fifthWay,firstFive,short,Coupling.three,Word.single,Word.append,charge,
      keptByFragments,keptFrag,TiedGrid.kf,inlE,fifthKey]
  have t : charge verifyFifth = {Sum.inl fifthKey} := by
    simp [verifyFifth,short,Word.single,Word.append,charge,keptByFragments,keptFrag,
      TiedGrid.kf,inlE,fifthKey]
  have a : charge extraPath = otherKeys := by
    rw [extraPath,charge_append,charge_append,pathPrice,s,Finset.union_singleton]
    exact Finset.union_eq_left.mpr (fun _ j => Finset.mem_insert_of_mem (sub j))
  refine ⟨a,?_,?_⟩
  · rw [otherWord,charge_append,a,t,Finset.union_singleton]
    exact Finset.insert_eq_of_mem (by simp [otherKeys])
  · have five := price
    change (fiveKeys.card : NNReal) = 5 at five
    change ((insert (Sum.inl fifthKey) fiveKeys).card : NNReal) = 6
    unfold fifthKey
    rw [Finset.card_insert_of_notMem (noWay false (0,2) fifthPlace false),Nat.cast_add,five]
    norm_num

theorem paidOther (C : NNReal) (b : Bool) (w : Word Fr gTwo gTwo) (z : Room)
    (go : Executes step w (launch b) z) (budget : charge w = otherKeys) :
    Executes step w (launch b) z ∧ charge w = otherKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε w = 6 * ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo (launch b) ⟨j,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (otherKeys ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨go,budget,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [budget,otherPrice.2.2,mul_comm]
  · change ((∃ t, Executes step w (launch b) t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [budget,otherPrice.2.2,and_iff_right ⟨_,go⟩]
  · intro j u
    simpa only [budget] using Seeker.Close124.fitsAfter C w go u


theorem sameNumber (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step extraPath (launch s) other ∧
    Executes step (prefixWord true true) (launch s) (waiting true true) ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) other sameMid ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (waiting true true) (joined true true) ∧
    sameMid.1.2 hub middle = (joined true true).1.2 hub middle ∧
    members other.1.2 ≠ members (waiting true true).1.2 ∧
    sameMid.1.2 ≠ (joined true true).1.2 ∧
    (∀ p, src p → servedAt C hr p other ∧ servedAt C hr p otherEnd ∧
      servedAt C hr p (waiting true true) ∧ servedAt C hr p (finished true true)) ∧
    Executes step otherWord (launch s) otherEnd ∧
    Executes step (checked true true true true) (launch s) (finished true true) ∧
    (∀ ε, Seeker.Price086.bill86 ε otherWord = 6 * ε ∧
      Seeker.Price086.bill86 ε (checked true true true true) = 6 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,otherWord⟩ ↔ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch s) ⟨gTwo,checked true true true true⟩ ↔ 6 ≤ cap C gTwo) := by
  obtain ⟨r,h,_⟩ := exactOriginal C hc hr s
  have g := (executes_append step _ _ _ _).mpr ⟨s3,pathRuns h.1,runFifth s3 field3⟩
  have p : Executes step extraPath (launch s) other :=
    (executes_append step _ _ _ _).mpr ⟨other,g,fifthReads⟩
  have w : Executes step otherWord (launch s) otherEnd :=
    (executes_append step _ _ _ _).mpr ⟨other,p,realDifference.1⟩
  obtain ⟨_,_,u,v,_⟩ := paidOther C s _ _ w otherPrice.2.1
  obtain ⟨x,y,_⟩ := runBoth h.1 true true
  obtain ⟨_,_,_,j,_,k,z,_⟩ := fullRead C hc hr s true true
  have ad := (paidSix true true C s _ _ j k).2.2.2.1
  refine ⟨r,h,p,x,⟨trivial,rfl⟩,y,fifthMiddle,collision.2.2.2.2,notSameField,?_,
    w,j,fun ε => ⟨u ε,z ε⟩,v,ad⟩
  intro t q
  obtain ⟨_,a,b,_⟩ := fifthService C hr t q
  obtain ⟨_,c,d,_⟩ := stillHeld C hr t q true true
  exact ⟨a,b,c,d⟩

end Seeker.Flanks201
