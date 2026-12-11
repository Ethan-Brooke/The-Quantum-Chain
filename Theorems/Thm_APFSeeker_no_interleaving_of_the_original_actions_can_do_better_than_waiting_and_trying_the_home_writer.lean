/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_no_interleaving_of_the_original_actions_can_do_better_than_waiting_and_trying_the_home_writer
title: Any separating three-key test has a separating wait and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: Any old-key distinction at either fixed depth requires a delayed original service that separates with no more second-way ticks. The converse holds with the whole spent prefix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_original_word_on_the_three_spent_keys_gives_the_same_answer_when_the_home_columns_match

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

theorem shortGains (n : ℕ) (bound : n ≤ 4) :
    gain n = (0,0) ↔ gain (n+2) = (0,0) := by
  have z : gain 0 = (1,0) := by decide +kernel
  have o : gain 1 = (0,0) := by decide +kernel
  obtain ⟨two,three,four,five,six⟩ := smallGains
  interval_cases n <;> norm_num [z,o,two,three,four,five,six]

/-- The equality of admissions is from the common original launch. The
unobserved second-way tick count bounds how far a home test must look. -/
theorem wordReduction (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (u : WordFrom Fr gTwo)
    (cost : resource gTwo u ⊆ keys)
    (tests : ∀ k, 3*(k+2) ≤ seconds u.2 →
      (InClass C gTwo x ⟨gTwo,complete b .recover k⟩ ↔
        InClass C gTwo x ⟨gTwo,complete b .onward k⟩)) :
    remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u := by
  have nz (j : ℕ) (bound : 3*j ≤ seconds u.2) :
      gain (depth b .recover + j) = (0,0) ↔ gain (depth b .onward + j) = (0,0) := by
    by_cases few : j < 2
    · have d : depth b .onward + j = depth b .recover + j + 2 := by simp [depth]; omega
      rw [d]
      apply shortGains
      cases b <;> simp [depth,previous102] <;> omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      rw [Nat.add_comm 2 k] at bound ⊢
      have e := tests k bound
      rw [whenService C hc hr run ad met,whenService C hc hr run ad met] at e
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact not_iff_not.mp e
  have h := matchAtStart run _ _ (seconds u.2) nz
  have eq := sameExecution u.2 (room101 (depth b .recover) y) (room101 (depth b .onward) y)
    cost rfl rfl h
  rw [routeFuture C hc hr run,routeFuture C hc hr run]
  exact and_congr (and_congr eq Iff.rfl) Iff.rfl

/-- A direct test of the zero pattern is equivalent to the entire language
of original three-key observations, for these two reached cuts. -/
theorem exactCriterion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    SameTests C x b ↔ ∀ k, (gain (previous102 b+k+2) = (0,0) ↔
      gain (previous102 b+k+4) = (0,0)) := by
  have one (k : ℕ) :
      (InClass C gTwo x ⟨gTwo,complete b .recover k⟩ ↔
        InClass C gTwo x ⟨gTwo,complete b .onward k⟩) ↔
      (gain (previous102 b+k+2) = (0,0) ↔ gain (previous102 b+k+4) = (0,0)) := by
    rw [whenService C hc hr run ad met,whenService C hc hr run ad met]
    rw [show depth b .onward + k + 2 = previous102 b + k + 4 from by simp [depth]; omega]
    exact not_iff_not
  constructor
  · intro yes k
    exact (one k).mp (yes ⟨gTwo,reuse k⟩ (reusePrice k).subset)
  · intro h u cost
    exact wordReduction C hc hr run ad met b u cost (fun k _ => (one k).mpr (h k))

theorem shortTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (u : WordFrom Fr gTwo)
    (cost : resource gTwo u ⊆ keys) (early : seconds u.2 + 3 * previous102 b < 15) :
    remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u := by
  apply wordReduction C hc hr run ad met b u cost
  intro k h
  rw [whenService C hc hr run ad met,whenService C hc hr run ad met]
  rw [show depth b .onward + k + 2 = depth b .recover + k + 2 + 2 from by simp [depth]; omega]
  exact not_congr (shortGains _ (by simp [depth]; omega))

/-- This premise is the precise scalar question, independent of the word.
No general evaluation of the home coefficient is assumed in exactCriterion. -/
theorem paritySuffices (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool)
    (support : ∀ n : ℕ, 2 ≤ n → (gain n = (0,0) ↔ n % 2 = 1)) :
    SameTests C x b := by
  apply (exactCriterion C hc hr run ad met b).2
  intro k
  rw [support _ (by omega),support _ (by omega)]
  omega

end Seeker.Before117
