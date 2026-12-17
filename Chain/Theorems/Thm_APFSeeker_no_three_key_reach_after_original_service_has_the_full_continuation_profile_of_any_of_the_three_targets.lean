/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_no_three_key_reach_after_original_service_has_the_full_continuation_profile_of_any_of_the_three_targets
title: Every reached three-key field differs from each mixed target on a standalone word and with capacity for one further record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: Every reached three-key field differs from each mixed target on a standalone word and with capacity for one further record. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_free_round_and_the_signed_targets_separate_at_exactly_four_spent_keys
import Theorems.Thm_APFSeeker_every_three_key_reach_from_the_original_service_is_odd_under_the_joint_reflection
import Theorems.Thm_APFSeeker_the_one_way_tests_exclude_every_three_key_representative_of_the_postflight_mixture

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFPaper6.TwoWaysGrid (openAt)
open Seeker.Trial150 (launch)

theorem visible {C : NNReal} (hc : 1 ≤ C) {x y : Room}
    (same : InClass C gTwo x = InClass C gTwo y ∨ (4 ≤ cap C gTwo ∧ paid C x = paid C y))
    (w : Word Fr gTwo gTwo) {r : Rec gTwo} (k : charge w = {r}) (n : r ∉ keys) :
    (∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z := by
  rcases same with e|⟨large,e⟩
  · have lim : calibration gTwo (charge w) ≤ cap C gTwo := by
      change ((charge w).card : NNReal) ≤ _
      rw [k,Finset.card_singleton,Nat.cast_one]
      exact le_trans hc (le_add_of_nonneg_right (by positivity))
    have f := congrFun e (⟨gTwo,w⟩ : WordFrom Fr gTwo)
    change ((∃ z, Executes step w x z) ∧ calibration gTwo (charge w) ≤ cap C gTwo) =
      ((∃ z, Executes step w y z) ∧ calibration gTwo (charge w) ≤ cap C gTwo) at f
    simpa only [lim,and_true] using Iff.of_eq f
  · have size : keys.card = 3 := by
      have t := ServingMotion.exact_bill site
      change (keys.card : NNReal) = 3 at t
      exact_mod_cast t
    have lim : calibration gTwo (keys ∪ charge w) ≤ cap C gTwo := by
      change ((keys ∪ charge w).card : NNReal) ≤ _
      rw [k,Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem n,size]
      norm_num
      exact large
    have f := congrFun e (⟨gTwo,w⟩ : WordFrom Fr gTwo)
    simpa only [paid,lim,and_true] using Iff.of_eq f

theorem cannotReplace (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (c d : ℤ) (hd : d ≠ 0) (w : Word Fr gTwo gTwo) (z : Room)
    (run : Executes step (Coupling.trial.append w) (launch b) z)
    (bill : charge (Coupling.trial.append w) = keys) :
    ∀ x ∈ [signed c d served, signed c d (move91 served), move91 (signed c d served)],
      InClass C gTwo x ≠ InClass C gTwo z ∧ (4 ≤ cap C gTwo → paid C x ≠ paid C z) := by
  obtain ⟨y,r,e⟩ := (executes_append step _ _ _ _).mp run
  have eq : y = served := (Pair083.reached83 _ r).symm.trans (Pair083.reached83 _ (Mirror209.named C hc hr b).2.1.1)
  subst y
  rw [charge_append,Coupling.cost.2.1] at bill
  have k := Finset.union_eq_left.mp bill
  have skew := oddReach w e k (by rw [ground]; exact skewStart)
  have seed : narrow 0 served.1.2 := by rw [ground]; exact Or.inr (.seed 0 site origin)
  have a := onBudget w e seed k
  intro x hx
  suffices h : ¬ (InClass C gTwo x = InClass C gTwo z ∨ (4 ≤ cap C gTwo ∧ paid C x = paid C z)) from
    ⟨fun q => h (.inl q),fun large q => h (.inr ⟨large,q⟩)⟩
  intro same
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact noDiagonal z skew ((visible hc same _ (cost true).1.1 (cost true).1.2.1).mp (homeTest c d hd).1)
  · apply topTest a c d hd
    intro side q t
    let f : Fr gTwo gTwo := .grid gTwo.2 (.mk (0,0) side q t)
    let key : Rec gTwo := .inl (TiedGrid.wayRec side (0,0) q t)
    have price : charge (Word.single f) = {key} := by
      simp [f,key,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    have fresh : key ∉ keys := by
      change key ∉ resource gTwo (pKeepTwo site).val
      rw [ServingMotion.original_records]
      simp [key,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
    have ans := visible hc same _ price fresh
    rw [runOne,runOne] at ans
    exact ans
  · have h := (visible hc same _ (cost true).2.1 (cost true).2.2.1).mp (returnTest c d hd).1
    exact noDiagonal (move91 z) (skewFlight _ skew) ((flyThen z _).mp h)
end

end Seeker.Profile210
