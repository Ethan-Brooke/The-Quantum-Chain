/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_three_reached_histories_have_exact_depth_profiles_and_the_two_middle_finishes_coincide_in_every_future_test
title: Crossed histories with identical continuation profiles and identical paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: For both outward choices each complete route is admitted and has its own full profile. The two-flight recovery and the one-flight keeper have the same answers to every continuation, even after charging their prefixes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeOriginalFinishesAndTheNextUseOfTheSameCompleteService
import Theorems.Thm_APFSeeker_the_named_original_service_supplies_both_unique_local_choices_and_keeps_the_full_continuation_bill
import Theorems.Thm_APFSeeker_the_original_return_word_executes_at_each_clock_and_prices_every_continuation

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.Offer115
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (laps101)

namespace Seeker.Reuse116

theorem routeFacts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) (r : Route) :
    let p := prefixWord b r
    let z := finish b r y
    Executes step p x z ∧ InClass C gTwo x ⟨gTwo,p⟩ ∧ satisfies C hr z ∧
    charge p = keys ∧ (∀ ε, bill86 ε p = 3*ε) ∧
    InClass C gTwo z = InClass C gTwo (room101 (depth b r) y) := by
  cases r
  · have paid := (costs b b (!b)).1
    obtain ⟨prof,task⟩ := restore C hr run b
    exact ⟨throughBoth run b,(pathAdmission C hc run b b (!b)).2 ⟨rfl,rfl⟩,task,paid,
      priced97 _ paid,prof⟩
  · obtain ⟨go,ad,task,paid,price⟩ := keeperAlternative C hc hr run b
    refine ⟨go,ad,task,paid,price,ReturnTest.agree_gives_same_profile C _ _ ?_⟩
    refine ⟨?_,?_,?_⟩
    · cases b <;> rfl
    · intro i
      obtain ⟨_,_,w,_,kept⟩ := (executes_append step Seeker.Coupling.motion (writeServe site) x y).1 run
      obtain ⟨_,eq⟩ := (ServingMotion.executes_iff site w y).1 kept
      rw [eq]
      change Fin 2 at i
      fin_cases i <;> rfl
    · intro j
      cases b <;> fin_cases j <;> rfl
  · obtain ⟨go,ad,task,paid,price⟩ := otherFlight C hc hr run b
    refine ⟨go,ad,task,paid,price,ReturnTest.agree_gives_same_profile C _ _ ?_⟩
    refine ⟨?_,?_,fun _ => by cases b <;> rfl⟩
    · cases b <;> rfl
    · intro i
      change Fin 2 at i
      fin_cases i
      · exact (keeperArms run).symm
      · cases b <;> rfl

/-- A priced future requires its own execution at the actual finish. A complete
receiver profile determines the answer after applying the same spent-key guard. -/
theorem chargedProfile (C : NNReal) {x z : Room} (p : LocalWord)
    (go : Executes step p x z) (paid : charge p = keys) (u : WordFrom Fr gTwo) :
    remaining C x p u ↔ InClass C gTwo z u ∧
      calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo := by
  unfold remaining
  rw [Seeker.Ring109.suffixAfterThreeKeys C p go paid]
  constructor
  · rintro ⟨exec,limit⟩
    refine ⟨⟨exec,?_⟩,limit⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card
      (show charge u.2 ⊆ keys ∪ charge u.2 from Finset.subset_union_right))) limit
  · exact fun h => ⟨h.1.1,h.2⟩

theorem routeFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) (r : Route) (u : WordFrom Fr gTwo) :
    remaining C x (prefixWord b r) u ↔ InClass C gTwo (room101 (depth b r) y) u ∧
      calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo := by
  obtain ⟨go,_,_,paid,_,prof⟩ := routeFacts C hc hr run b r
  rw [chargedProfile C _ go paid,prof]

theorem crossed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) :
    InClass C gTwo (finish true .recover y) = InClass C gTwo (finish false .keep y) ∧
    remaining C x (prefixWord true .recover) = remaining C x (prefixWord false .keep) ∧
    remaining C x (prefixWord true .keep) = remaining C x (prefixWord false .onward) := by
  obtain ⟨_,_,_,_,_,p⟩ := routeFacts C hc hr run true .recover
  obtain ⟨_,_,_,_,_,q⟩ := routeFacts C hc hr run false .keep
  refine ⟨?_,?_,?_⟩
  · rw [p,q]; rfl
  · funext u
    rw [routeFuture C hc hr run true .recover,routeFuture C hc hr run false .keep]
    rfl
  · funext u
    rw [routeFuture C hc hr run true .keep,routeFuture C hc hr run false .onward]
    rfl

/-- This quantifies over every question about the entire future, including a
family of tests. A prior depth label would be additional information. -/
theorem noReceiverOnly (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) :
    ¬ ∃ accept : (WordFrom Fr gTwo → Prop) → Prop, ∀ b,
      accept (remaining C x (prefixWord b .recover)) ∧
      ¬ accept (remaining C x (prefixWord b .keep)) := by
  rintro ⟨accept,ok⟩
  apply (ok false).2
  rw [← (crossed C hc hr run).2.1]
  exact (ok true).1

end Seeker.Reuse116
