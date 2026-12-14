/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_the_grids_turn_on_two_rings_is_a_knock_of_the_second_then_sum_and_difference_it_carries_the_exchange_and_a_double_knock_to_holds_and_a_single_knock_to_none
title: The grid's turn on two rings is a knock of the second, then sum and difference. It carries the exchange and a
 double knock to holds, and a single knock to none
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's tee-up of 07:35 (filed 07:27), answering Sib 444: "relay ∘ σ = diag(i, −i) ∘ σ ∘ relay", by
 hand and checked numerically; typed here. The author, 07:35: "See updates". Used: this packet's sixteenth file
 (turnRings, quarter, relay_on_two_rings) and its seventeenth definitions (exch, knock0, knock1, scaleBoth, sumDiff).
status: THEOREMS. Not a ruling.
statement: in words. On two rings' numbers, where the grid's turn onto the next axis is turnRings (sixteenth file,
 relay_on_two_rings):
 1. (the_turn_is_a_knock_of_the_second_ring_then_sum_and_difference) The turn is: knock the second ring, then take
    the sum and the difference.
 2. (sum_and_difference_twice_is_twice) Sum and difference done twice is each ring's number doubled.
 3. (the_builders_identity) Exchanging the rings, then turning, is turning, then exchanging, then knocking the first
    ring once and the second three times: relay ∘ σ = diag(i, −i) ∘ σ ∘ relay.
 4. (the_turn_carries_the_second_rings_double_knock_to_the_exchange) Knocking the second ring twice, then turning,
    is turning, then exchanging.
 5. (the_turn_carries_one_rings_knock_to_no_ring_map) Knocking the first ring once, then turning, is turning then
    no map that multiplies each ring by a Gaussian number, with or without the exchange: a single knock goes to no
    such map at all, so to no hold.
note: So the turn carries the exchange (record 144's move) and the double knock of one ring to holds, and the common
 knock to itself (sixteenth file), but a single knock of one ring to no hold. In the literature's names, read only:
 on two rings the 32 holds are the monomial maps with entries 1, i, −1, −i; sum and difference is the Hadamard
 matrix unnormalized; the knock of one ring is the phase gate; so the turn is √2 times H after S, a Clifford map,
 which carries the Pauli maps to Pauli maps and the phase gate out of the monomial ones. Nothing here is a qubit,
 a Hilbert space or a normalization. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_OnTwoRingsNumbersTheExchangeAKnockOfEachRingAMapByAGaussianNumberOnEachRingAndTheSumAndTheDifference

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RingsAsFields

/-- 1. The turn is a knock of the second ring, then sum and difference. -/
theorem the_turn_is_a_knock_of_the_second_ring_then_sum_and_difference (w : Fin 2 → GaussianInt) :
    turnRings w = sumDiff (knock1 w) := by
  funext i
  fin_cases i <;> rfl

/-- 2. Sum and difference done twice doubles each ring's number. -/
theorem sum_and_difference_twice_is_twice (w : Fin 2 → GaussianInt) : sumDiff (sumDiff w) = scaleBoth 2 2 w := by
  funext i
  fin_cases i <;> simp [sumDiff, scaleBoth] <;> ring

/-- 3. The builder's identity: relay ∘ σ = diag(i, −i) ∘ σ ∘ relay. -/
theorem the_builders_identity (w : Fin 2 → GaussianInt) :
    turnRings (exch w) = scaleBoth quarter (-quarter) (exch (turnRings w)) := by
  have hq : quarter * quarter = -1 := by decide
  funext i
  fin_cases i <;> simp [turnRings, exch, scaleBoth] <;> linear_combination (w 1) * hq

/-- 4. The second ring knocked twice, then the turn, is the turn, then the exchange. -/
theorem the_turn_carries_the_second_rings_double_knock_to_the_exchange (w : Fin 2 → GaussianInt) :
    turnRings (knock1 (knock1 w)) = exch (turnRings w) := by
  have hq : quarter * quarter = -1 := by decide
  funext i
  fin_cases i
  · simp [turnRings, knock1, exch]
    linear_combination (quarter * w 1) * hq
  · simp [turnRings, knock1, exch]
    linear_combination (-(quarter * w 1)) * hq

/-- 5. A single knock of one ring goes to no map by a Gaussian number on each ring, with or without the
exchange. -/
theorem the_turn_carries_one_rings_knock_to_no_ring_map (a b : GaussianInt) :
    ¬ (∀ w, turnRings (knock0 w) = scaleBoth a b (turnRings w)) ∧
      ¬ (∀ w, turnRings (knock0 w) = scaleBoth a b (exch (turnRings w))) := by
  have hqq : quarter * quarter = -1 := by decide
  have hne : quarter ≠ -1 := by decide
  have hne' : quarter ≠ 1 := by decide
  constructor
  · intro h
    have h1 := congrFun (h ![1, 0]) 0
    have h2 := congrFun (h ![0, 1]) 0
    simp [turnRings, knock0, scaleBoth] at h1 h2
    rw [← h1, hqq] at h2
    exact hne h2
  · intro h
    have h1 := congrFun (h ![1, 0]) 0
    have h2 := congrFun (h ![0, 1]) 0
    simp [turnRings, knock0, scaleBoth, exch] at h1 h2
    rw [← h1, hqq, neg_neg] at h2
    exact hne' h2

end APFSib.MobiusOccupant.RingsAsFields
