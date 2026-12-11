/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_zero_pattern_for_even_and_odd_returns_is_equivalent_to_agreement_of_every_three_key_test
title: The exact scalar condition for arbitrary tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: For either outward depth the three-key language agrees exactly if every positive even length returns and the odd lengths from three onward are dark. Any short separator needs a new key.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_no_interleaving_of_the_original_actions_can_do_better_than_waiting_and_trying_the_home_writer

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

theorem supportIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    SameTests C x b ↔ ∀ n : ℕ, 2 ≤ n → (gain n = (0,0) ↔ n % 2 = 1) := by
  refine ⟨?_,paritySuffices C hc hr run ad met b⟩
  intro h
  have periodic := (exactCriterion C hc hr run ad met b).1 h
  obtain ⟨two,three,four,_⟩ := smallGains
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 4
    · interval_cases n <;> norm_num [two,three,four]
    · have bit : previous102 b ≤ 1 := by cases b <;> decide
      let k := n - previous102 b - 4
      have a : previous102 b + k + 4 = n := by unfold k; omega
      have c : previous102 b + k + 2 = n-2 := by omega
      have e := periodic k
      rw [a,c] at e
      rw [← e,ih (n-2) (by omega) (by omega)]
      omega

theorem paidKeys {g : Ctx} (p : Word Fr gTwo gTwo) (w : Word Fr gTwo g)
    (paid : charge p = keys) :
    (charge (p.append w)).card ≤ 3 ↔ charge w ⊆ keys := by
  have size : keys.card = 3 := by
    have h := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at h
    exact_mod_cast h
  rw [charge_append,paid,← size]
  constructor
  · intro small
    have eq := Finset.eq_of_subset_of_card_le (s := keys) (t := keys ∪ charge w)
      Finset.subset_union_left small
    exact Finset.Subset.trans Finset.subset_union_right eq.symm.subset
  · intro h
    rw [Finset.union_eq_left.mpr h]

theorem shortPrice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (u : WordFrom Fr gTwo)
    (early : seconds u.2 + 3 * previous102 b < 15)
    (different : ¬ (remaining C x (prefixWord b .recover) u ↔
      remaining C x (prefixWord b .onward) u)) :
    ∀ r, 4 ≤ (charge ((prefixWord b r).append u.2)).card := by
  intro r
  obtain ⟨_,_,_,paid,_⟩ := routeFacts C hc hr run b r
  by_contra h
  have cost := (paidKeys _ u.2 paid).1 (by omega)
  exact different (shortTests C hc hr run ad met b u cost early)

end Seeker.Before117
