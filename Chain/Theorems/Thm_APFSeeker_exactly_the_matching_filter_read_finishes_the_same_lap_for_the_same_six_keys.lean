/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_exactly_the_matching_filter_read_finishes_the_same_lap_for_the_same_six_keys
title: Each fixed read succeeds exactly for its own setting with the same full finish, task and price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Each fixed read succeeds exactly for its own setting with the same full finish, task and price. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_six_keys_are_necessary_and_sufficient_for_unequal_arrivals_on_the_prescribed_second_way_flight
import Theorems.Thm_APFSeeker_the_two_local_settings_are_separate_offers_and_their_retained_addresses_reveal_both
import Theorems.Thm_APFSeeker_the_original_three_key_service_extends_to_four_six_key_arrivals_at_one_receiver
import Definitions.Def_APFSeeker_TheReadingOfTheChosenFilterOnTheClosingLap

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

theorem query (c d : Bool) (x y : Room) :
    Executes step (readLap c d) x y ↔
      x.1.1 (addr c d) = true ∧ y = carry x (right x.1.2) := by
  unfold readLap addr
  split
  · constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨g,rfl⟩,rfl⟩
  · constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨g,rfl⟩,_,⟨_,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨g,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem reply (a b c d : Bool) (z : Room) :
    Executes step (readLap c d) (waiting a b) z ↔
      (a = c ∧ b = d) ∧ z = finished a b := by
  rw [query]
  exact and_congr (retained a b c d).2 Iff.rfl

theorem readCost (c d : Bool) : charge (readLap c d) = {Sum.inl (addr c d)} := by
  unfold readLap addr
  split <;> simp [Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem matchCost (a b : Bool) : charge (checked a b a b) = sixKeys a b := by
  rw [checked,charge_append,preCost,readCost,Finset.union_singleton]
  exact Finset.insert_eq_of_mem (by simp [sixKeys])

theorem fullRead (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s a b : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    (∀ c d, InClass C gTwo (launch s) ⟨gTwo,checked a b c d⟩ ↔
      (a = c ∧ b = d) ∧ 6 ≤ cap C gTwo) ∧
    Executes step (checked a b a b) (launch s) (finished a b) ∧
    (∀ p, src p → servedAt C hr p (finished a b)) ∧
    charge (checked a b a b) = sixKeys a b ∧
    (∀ ε, Seeker.Price086.bill86 ε (checked a b a b) = 6 * ε) ∧
    (∀ {g : Ctx} (w : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(checked a b a b).append w⟩ ↔
      (∃ y, Executes step w (finished a b) y) ∧ calibration gTwo (sixKeys a b ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,h,_⟩ := exactOriginal C hc hr s
  have p := (runBoth h.1 a b).1
  have t := (reply a b a b (finished a b)).mpr ⟨⟨rfl,rfl⟩,rfl⟩
  have q : Executes step (checked a b a b) (launch s) (finished a b) :=
    (executes_append step _ _ _ _).mpr ⟨waiting a b,p,t⟩
  obtain ⟨_,k,u,v,f⟩ := paidSix a b C s _ _ q (matchCost a b)
  refine ⟨r,h,?_,q,fun x g => (stillHeld C hr x g a b).2.2.1,k,u,f⟩
  intro c d
  constructor
  · intro fit
    have cond := (Seeker.Close124.fitsAfter C (prefixWord a b) p (readLap c d)).mp fit
    obtain ⟨z,run⟩ := cond.1
    obtain ⟨⟨rfl,rfl⟩,_⟩ := (reply a b c d z).mp run
    exact ⟨⟨rfl,rfl⟩,v.mp fit⟩
  · rintro ⟨⟨rfl,rfl⟩,he⟩
    exact v.mpr he

end Seeker.Flanks201
