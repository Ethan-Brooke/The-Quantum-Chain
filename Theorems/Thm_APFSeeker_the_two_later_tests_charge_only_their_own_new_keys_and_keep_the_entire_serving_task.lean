/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_two_later_tests_charge_only_their_own_new_keys_and_keep_the_entire_serving_task
title: The two positive entries can be acquired and read in sequence with the full task and exact prefix costs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: The two positive entries can be acquired and read in sequence with the full task and exact prefix costs. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_writer_serves_all_four_products_and_the_original_pairing_decides_which_tests_can_run

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem keepAny (C : NNReal) (hr : Respects C) {y : Room} (met : Return.satisfies C hr y)
    (p q : Bool) :
    Return.satisfies C hr (endRoom (joined y)) ∧
    Return.satisfies C hr (endRoom (first (joined y) p)) ∧
    Return.satisfies C hr (endRoom (last (joined y) p q)) := by
  have a : Return.satisfies C hr (endRoom (joined y)) :=
    keptTask C hr _ _ met rfl rfl
  have b : Return.satisfies C hr (endRoom (first (joined y) p)) :=
    keptTask C hr _ _ met (notPair (joined y) true p) rfl
  exact ⟨a,b,keptTask C hr _ _ b (notPair (first (joined y) p) false q) rfl⟩

theorem launchRun {x y : Room} (h : Executes step Coupling.trial x y) :
    Executes step launch x (joined y) :=
  (executes_append step _ _ _ _).mpr ⟨_,h,(freeHops y).2.2.2.2.1⟩

theorem unpriced {x y : Room} (h : Executes step Coupling.trial x y) (p q : Bool) :
    (∃ z, Executes step (twice p q) x z) ↔ ∃ t, Executes step (test p q) (joined y) t := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨v,t,_⟩ := (executes_append step _ _ _ _).mp e
    obtain ⟨u,f,g⟩ := (executes_append step _ _ _ _).mp t
    have eq := (Pair083.reached83 _ f).symm.trans (Pair083.reached83 _ (launchRun h))
    exact ⟨v,eq ▸ g⟩
  · rintro ⟨t,e⟩
    exact ⟨endRoom t,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun h,e⟩,(finish t).1⟩⟩

theorem admission (C : NNReal) {x y : Room} (h : Executes step Coupling.trial x y) (p q : Bool) :
    InClass C gTwo x ⟨gTwo,twice p q⟩ ↔
    (∃ t, Executes step (test p q) (joined y) t) ∧ 5 ≤ cap C gTwo := by
  change ((∃ z, Executes step (twice p q) x z) ∧ calibration gTwo (charge (twice p q)) ≤ _) ↔ _
  rw [unpriced h,(charges p q).2,(counts p q).2]

theorem acquired (C : NNReal) (hr : Respects C) {x y : Room}
    (h : Executes step Coupling.trial x y) (ok : Return.satisfies C hr y) (p q : Bool)
    (liveTest : ∃ z, Executes step (test p q) (joined y) z) :
    let s := joined y
    let r := endRoom (last s p q)
    history C hr x passive (endRoom s) keys 3 ∧
    history C hr x (once p) (endRoom (first s p)) (four p) 4 ∧
    history C hr x (twice p q) r (five p q) 5 ∧
    r.1.1 (entry true p) = true ∧ r.1.1 (entry false q) = true := by
  intro s r
  obtain ⟨t,et⟩ := liveTest
  obtain ⟨j,eq⟩ := (readIff _ _ _ _).mp et
  subst t
  have e₁ := firstRun s p (show runs (takeSide true p) s from ⟨pos q,allowsFirst p q _ j⟩)
  have e₀ : Executes step passive x (endRoom s) :=
    (executes_append step _ _ _ _).mpr ⟨_,launchRun h,(finish s).1⟩
  have e₄ : Executes step (once p) x (endRoom (first s p)) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun h,e₁⟩,(finish _).1⟩
  have e₅ : Executes step (twice p q) x r :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun h,et⟩,(finish _).1⟩
  obtain ⟨k₀,k₁,k₂⟩ := keepAny C hr ok p q
  exact ⟨⟨e₀,k₀,passiveCost,Relative225.price C _ _ _ e₀ _ passiveCost _ basic⟩,
    ⟨e₄,k₁,(charges p q).1,Relative225.price C _ _ _ e₄ _ (charges p q).1 _ (counts p q).1⟩,
    ⟨e₅,k₂,(charges p q).2,Relative225.price C _ _ _ e₅ _ (charges p q).2 _ (counts p q).2⟩,
    bothKept s p q⟩

end Seeker.Fork240
