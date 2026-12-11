/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_first_extra_key_separates_the_two_reached_histories_exactly_when_the_whole_budget_allows_four
title: A single tested side off home separates the reached histories at four keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: At each fixed depth this explicit extra test runs on the onward finish and fails on return. Its whole price is four. When admitted, its terminal state retains every member of the original carried task.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_zero_pattern_for_even_and_odd_returns_is_equivalent_to_agreement_of_every_three_key_test

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

open Seeker.Radius102 (test probeKey elapsed distinguish102)
open Seeker.Coupling (height)

private theorem fourth (q : V3) :
    charge (test .first q) = {probeKey .first q} ∧ probeKey .first q ∉ keys ∧
    calibration gTwo (keys ∪ charge (test .first q)) = 4 := by
  have cost : charge (test .first q) = {probeKey .first q} := by
    simp [test,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,probeKey,inlE]
  have fresh : probeKey .first q ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [probeKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]
  refine ⟨cost,fresh,?_⟩
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  rw [cost,Finset.union_comm,Finset.singleton_union]
  change ((insert (probeKey .first q) keys).card : NNReal) = 4
  rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,old]
  norm_num

private theorem keepsTask (C : NNReal) (hr : Respects C) {y z : Room} (q : V3)
    (met : satisfies C hr y) (run : Executes step (test .first q) y z) : satisfies C hr z := by
  obtain ⟨w,⟨_,rfl⟩,eq⟩ := run
  change _ = z at eq
  subst z
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val y = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with a | a
  · subst d
    change Function.update y.1.1 (TiedGrid.wayRec false (0,0) q true) true
      (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by simp [TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    exact ok

theorem extraAddress (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    ∃ q : V3, height q = elapsed (depth b .onward) .first ∧
      let w := test .first q
      let cost := probeKey .first q
      cost ∉ keys ∧ seconds w = 0 ∧
      (∀ r, charge ((prefixWord b r).append w) = insert cost keys ∧
        ∀ ε, bill86 ε ((prefixWord b r).append w) = 4*ε) ∧
      (∃ z, Executes step w (finish b .onward y) z ∧ satisfies C hr z ∧
        Executes step ((prefixWord b .onward).append w) x z) ∧
      (¬ ∃ z, Executes step w (finish b .recover y) z) ∧
      ¬ remaining C x (prefixWord b .recover) ⟨gTwo,w⟩ ∧
      (remaining C x (prefixWord b .onward) ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) := by
  have hy : y ∈ Seeker.Lineage092.served92 C hr x := ⟨x,rfl,ad,run,met⟩
  obtain ⟨q,hq,yes,no⟩ := distinguish102 C hc hr x y x y hy hy
    (depth b .recover) (depth b .onward) (by simp [depth]) .first
  let w : Word Fr gTwo gTwo := test .first q
  obtain ⟨ch,fresh,bill⟩ := fourth q
  have bound : calibration gTwo (keys ∪ charge w) = 4 := bill
  obtain ⟨go,_,full,paid,_,eq⟩ := routeFacts C hc hr run b .onward
  obtain ⟨_,_,_,_,_,back⟩ := routeFacts C hc hr run b .recover
  have a : InClass C gTwo (finish b .onward y) ⟨gTwo,w⟩ := by rw [eq]; exact yes
  have d : ¬ InClass C gTwo (finish b .recover y) ⟨gTwo,w⟩ := by rw [back]; exact no
  obtain ⟨z,exec⟩ := a.1
  refine ⟨q,hq,fresh,rfl,?_,⟨z,exec,keepsTask C hr q full exec,
    (executes_append step _ _ _ _).2 ⟨_,go,exec⟩⟩,?_,?_,?_⟩
  · intro r
    obtain ⟨_,_,_,spent,_⟩ := routeFacts C hc hr run b r
    have h : charge ((prefixWord b r).append w) = keys ∪ charge w := by
      rw [charge_append,spent]
    constructor
    · change charge ((prefixWord b r).append w) = insert (probeKey .first q) keys
      rw [h,show charge w = {probeKey .first q} from ch,Finset.union_comm,Finset.singleton_union]
    · intro ε
      change ε * calibration gTwo (charge ((prefixWord b r).append w)) = 4*ε
      rw [h,bound,mul_comm]
  · exact fun ok => d ⟨ok,a.2⟩
  · intro possible
    exact no ((routeFuture C hc hr run b .recover ⟨gTwo,w⟩).1 possible).1
  · change InClass C gTwo x ⟨gTwo,(prefixWord b .onward).append w⟩ ↔ _
    rw [Seeker.Ring109.suffixAfterThreeKeys C _ go paid,bound]
    exact and_iff_right ⟨z,exec⟩

end Seeker.Before117
