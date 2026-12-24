/-
name: APFSib_the_proposition_if_each_ring_at_a_place_of_two_is_a_way_of_everything_there_a_step_of_either_is_one_act_and_what_is_read_is_the_sum_of_its_pairs_and_no_ring_is_left_out
title: The proposition: if each ring at a place of two is a way of everything there, a step of either is one act, and what is read is the sum of its pairs, and no ring is left out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the proposition in full, and two alike at one place, Closet 70ca4dd93 and 2584c4e32, 23 December 2026, on the author's words to him of 10:31, "i think we need to fully formalize our proposition first",
 and 10:40, "yes"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the tree's own held rings, with the tree's own knock (the_rings_are_the_trees).
 1. the_proposition: no ring is one's alone; a step of either is one and the same act and turns what is read one quarter, the same way round; each ring sits at one way of the one with one way of the other; what is
    read is the sum of those pairs, and no ring is left out.
 2. what_is_read_is_the_pair_of_their_two_numbers, the_rule_exists_and_is_one, on_the_tree: with one ring for each ring of the one with each of the other, and first with first first, it is the product, and `pairOf`.
 3. a_step_of_either_is_the_common_knock, of_what_is_held_together, exactly: the place by itself does not tell the step; of what is held together the premise holds at any place; and the premise is exactly that the
    two steps are one act.
 4. Controls: without_E, without_the_own_step, without_the_start.
note: Asked: that each ring is a way of everything there; that a ring at a way of mine is mine and takes one knock in my step (records 247 and 248, counted inside P10); that rings side by side add; and, for the pair of two
 given numbers, one ring for each ring of the one with each of the other. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead

set_option autoImplicit false

namespace APFSib.Proposition

variable {There : Type} {Way : There → Type} {Ring : Type}

/-- **Line 2. No ring is one's alone.** -/
theorem no_ring_is_ones_alone (P : Place There Way Ring) (E : P.EachRingIsAWayOfEverything) (r : Ring) (t s : There) :
    P.IsOf r t ∧ P.IsOf r s := ⟨E r t, E r s⟩

/-- **Line 3. A step of either is one and the same act:** one knock of every ring there. -/
theorem a_step_of_either_is_one_act (P : Place There Way Ring) (E : P.EachRingIsAWayOfEverything) (t s : There) (x : Ring → Bool × Bool) :
    P.step t x = P.step s x ∧ P.step t x = fun r => knock (x r) := by
  have go : ∀ u, P.step u x = fun r => knock (x r) := fun u => funext fun r => if_pos (E r u)
  exact ⟨(go t).trans (go s).symm, go t⟩

/-- One knock is one quarter turn forward. -/
theorem a_knock_is_a_quarter_turn (q : Bool × Bool) : num (knock q) = I * num q := by
  obtain ⟨a, b⟩ := q; cases a <;> cases b <;> decide

variable {Two : Fin 2 → Type}

/-- **Line 4, first half. Each ring sits at one of the one's ways together with one of the other's,** and at no second pair. -/
theorem each_ring_sits_at_one_pair_of_ways (P : Place (Fin 2) Two Ring) (E : P.EachRingIsAWayOfEverything) (r : Ring) :
    ∃! p : Two 0 × Two 1, P.at_ r 0 = some p.1 ∧ P.at_ r 1 = some p.2 := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (E r 0)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (E r 1)
  exact ⟨(i, j), ⟨hi, hj⟩, fun q hq =>
    Prod.ext (Option.some.inj (hq.1.symm.trans hi)) (Option.some.inj (hq.2.symm.trans hj))⟩

/-- **Line 4, second half. Each ring is a pair, and what is read is the sum of those pairs.** -/
theorem what_is_read_is_the_sum_of_its_pairs [Fintype Ring] [∀ t, DecidableEq (Two t)] (P : Place (Fin 2) Two Ring)
    (x : Ring → Bool × Bool) (i : Two 0) (j : Two 1) : P.reads x i j = ∑ r, P.onesPart x r i * P.othersPart r j := by
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Place.onesPart Place.othersPart
  by_cases a : P.at_ r 0 = some i <;> by_cases b : P.at_ r 1 = some j <;> simp [a, b]

/-- "and nothing more": no ring is left out of the reading. Summed over all pairs of ways, what is read is every ring there, once. -/
theorem nothing_is_left_out [Fintype Ring] [∀ t, DecidableEq (Two t)] [∀ t, Fintype (Two t)] (P : Place (Fin 2) Two Ring)
    (E : P.EachRingIsAWayOfEverything) (x : Ring → Bool × Bool) : ∑ i, ∑ j, P.reads x i j = ∑ r, num (x r) := by
  unfold Place.reads
  rw [← Finset.sum_product', Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨p, hp, u⟩ := each_ring_sits_at_one_pair_of_ways P E r
  rw [Finset.sum_eq_single p (fun q _ ne => if_neg fun h => ne (u q h)) (by simp), if_pos hp]

/-- **THE PROPOSITION.** Let two be at one place, and let each ring at the place be a way of everything that is there. Then
* no ring is one's alone;
* a step of the one and a step of the other are one and the same act, and by either what is read turns one quarter, the same way round;
* each ring sits at one way of the one with one way of the other;
* what is read is the sum of those pairs, and no ring is left out. -/
theorem the_proposition [Fintype Ring] [∀ t, DecidableEq (Two t)] [∀ t, Fintype (Two t)] (P : Place (Fin 2) Two Ring)
    (E : P.EachRingIsAWayOfEverything) (x : Ring → Bool × Bool) :
    (∀ r, P.IsOf r 0 ∧ P.IsOf r 1) ∧
    (P.step 0 x = P.step 1 x ∧ ∀ i j, P.reads (P.step 0 x) i j = I * P.reads x i j ∧ P.reads (P.step 1 x) i j = I * P.reads x i j) ∧
    (∀ r, ∃! p : Two 0 × Two 1, P.at_ r 0 = some p.1 ∧ P.at_ r 1 = some p.2) ∧
    (∀ i j, P.reads x i j = ∑ r, P.onesPart x r i * P.othersPart r j) ∧
    ∑ i, ∑ j, P.reads x i j = ∑ r, num (x r) := by
  have turn : ∀ i j, P.reads (fun r => knock (x r)) i j = I * P.reads x i j := by
    intro i j
    unfold Place.reads
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split
    · exact a_knock_is_a_quarter_turn _
    · rw [mul_zero]
  refine ⟨fun r => no_ring_is_ones_alone P E r 0 1, ⟨(a_step_of_either_is_one_act P E 0 1 x).1, fun i j => ?_⟩,
    each_ring_sits_at_one_pair_of_ways P E, what_is_read_is_the_sum_of_its_pairs P x, nothing_is_left_out P E x⟩
  rw [(a_step_of_either_is_one_act P E 0 1 x).2, (a_step_of_either_is_one_act P E 1 0 x).2]
  exact ⟨turn i j, turn i j⟩

/-- **There is exactly one such rule, and its number is the product.** -/
theorem the_number_for_both {F : Bool × Bool → Bool × Bool → Bool × Bool} (h : ForBoth F) (a b : Bool × Bool) :
    num (F a b) = num a * num b := by
  have k : ∀ q : Bool × Bool, q = (false, false) ∨ q = knock (false, false) ∨ q = knock (knock (false, false)) ∨
      q = knock (knock (knock (false, false))) := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  have o := h.one; have t := h.other; have s := h.start
  rcases k a with rfl | rfl | rfl | rfl <;> rcases k b with rfl | rfl | rfl | rfl <;>
    simp only [o, t, s, a_knock_is_a_quarter_turn] <;> simp only [num] <;> ring

theorem the_rule_exists_and_is_one : ∃! F : Bool × Bool → Bool × Bool → Bool × Bool, ForBoth F := by
  let f : Bool × Bool → Bool × Bool → Bool × Bool
    | (false, false), b => b
    | (true, false), b => knock b
    | (true, true), b => knock (knock b)
    | (false, true), b => knock (knock (knock b))
  have hf : ForBoth f := ⟨by decide, by decide, by decide⟩
  have inj : ∀ p q : Bool × Bool, num p = num q → p = q := by decide
  exact ⟨f, hf, fun G hG => funext fun a => funext fun b => inj _ _ ((the_number_for_both hG a b).trans (the_number_for_both hf a b).symm)⟩

/-- **The pair.** Each ring for both is at a way of everything, and what is read is the product of the two numbers. -/
theorem what_is_read_is_the_pair_of_their_two_numbers {W : Fin 2 → Type} [∀ t, DecidableEq (W t)] {R S : Type} [Fintype R] [Fintype S]
    (w : R → W 0) (u : S → W 1) (x : R → Bool × Bool) (y : S → Bool × Bool) {F : Bool × Bool → Bool × Bool → Bool × Bool} (h : ForBoth F)
    (i : W 0) (j : W 1) : (both w u).EachRingIsAWayOfEverything ∧
      (both w u).reads (fun p => F (x p.1) (y p.2)) i j = alone w x i * alone u y j := by
  refine ⟨fun p t => by fin_cases t <;> rfl, ?_⟩
  unfold Place.reads alone
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have e : ((both w u).at_ (r, s) 0 = some i ∧ (both w u).at_ (r, s) 1 = some j) ↔ (w r = i ∧ u s = j) := by simp [both]
  by_cases a : w r = i <;> by_cases b : u s = j <;> simp [e, a, b, the_number_for_both h]

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf jquarter)

theorem on_the_tree (a b : Num4) (J : Joint2) (i j : Fin 2) :
    four (pairOf a b) i j = two a i * two b j ∧ four (jquarter J) i j = I * four J i j := by
  constructor <;> fin_cases i <;> fin_cases j <;> ext <;>
    simp [four, two, pairOf, APFPaper6.TwoWays.cmul, jquarter, APFPaper6.TwoWays.quarter, I] <;> ring

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock)

open APFAuditor.Home275 (z)

/-- The rings here are the tree's: the knock is the tree's own, and the two signs of a ring are `1 + i` times its number. -/
theorem the_rings_are_the_trees {n : ℕ} (o : Outs n) (r s : Fin n) :
    ringOf (cknock o) r = knock (ringOf o r) ∧
    ringOf (APFAuditor.Home275.one s o) r = (if r = s then knock (ringOf o r) else ringOf o r) ∧
    (⟨z (ringOf o r).1, z (ringOf o r).2⟩ : GaussianInt) = ⟨1, 1⟩ * num (ringOf o r) := by
  have c : ringOf (cknock o) r = knock (ringOf o r) := by simp [ringOf, knock, cknock]
  refine ⟨c, ?_, ?_⟩
  · by_cases h : r = s
    · rw [if_pos h, ← c]; simp [ringOf, APFAuditor.Home275.one, h]
    · rw [if_neg h]; simp [ringOf, APFAuditor.Home275.one, h]
  · generalize ringOf o r = q
    obtain ⟨a, b⟩ := q; cases a <;> cases b <;> decide

/-- **So a step of either is the common knock of the place.** By itself the place does not tell it. It is told against a ring elsewhere. -/
theorem a_step_of_either_is_the_common_knock {n : ℕ} (P : Place There Way (Fin n)) (E : P.EachRingIsAWayOfEverything) (t : There) (o : Outs n) :
    P.step t (ringOf o) = ringOf (cknock o) := by
  rw [(a_step_of_either_is_one_act P E t t _).2]
  exact funext fun r => ((the_rings_are_the_trees o r r).1).symm

/-- **At any place whatever, (E) holds of what is held together.** So the proposition holds of that, and nothing is asked of the rest. -/
theorem of_what_is_held_together (P : Place There Way Ring) : P.together.EachRingIsAWayOfEverything := fun r t => r.2 t

/-- **(E) is just what is needed.** Of rings that are of the one or of the other, a step of either is one act exactly when (E). -/
theorem exactly (P : Place (Fin 2) Two Ring) (some_ones : ∀ r, P.IsOf r 0 ∨ P.IsOf r 1) :
    P.EachRingIsAWayOfEverything ↔ ∀ x, P.step 0 x = P.step 1 x := by
  constructor
  · intro E x; exact (a_step_of_either_is_one_act P E 0 1 x).1
  · intro e r t
    have h := congrFun (e fun _ => (false, false)) r
    have k := some_ones r
    revert h k
    unfold Place.step Place.IsOf
    have : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    rcases this t with rfl | rfl <;> cases (P.at_ r 0).isSome <;> cases (P.at_ r 1).isSome <;> simp [knock]

/-- **Leave out (E):** one ring each, side by side. The two steps differ. -/
theorem without_E : ∃ P : Place (Fin 2) (fun _ => Fin 1) (Fin 2), (∀ r, P.IsOf r 0 ∨ P.IsOf r 1) ∧ ∃ x, P.step 0 x ≠ P.step 1 x := by
  refine ⟨⟨fun r t => if r = t then some 0 else none⟩, fun r => ?_, fun _ => (false, false), fun h => ?_⟩
  · fin_cases r <;> simp [Place.IsOf]
  · exact absurd (congrFun h 0) (by decide)

/-- **Leave out "one knock, and forward":** let the other's step go back. Every ring is still of both, and the two steps are opposite. -/
theorem without_the_own_step (q : Bool × Bool) :
    num (knock (knock (knock q))) = -(I * num q) ∧ num (knock q) ≠ num (knock (knock (knock q))) := by
  obtain ⟨a, b⟩ := q; cases a <;> cases b <;> decide

/-- **Leave out "first with first is first":** the pair is still the pair, but for one common quarter turn. -/
theorem without_the_start {F : Bool × Bool → Bool × Bool → Bool × Bool} (one : ∀ a b, F (knock a) b = knock (F a b))
    (other : ∀ a b, F a (knock b) = knock (F a b)) (a b : Bool × Bool) :
    num (F a b) = num (F (false, false) (false, false)) * (num a * num b) := by
  have k : ∀ q : Bool × Bool, q = (false, false) ∨ q = knock (false, false) ∨ q = knock (knock (false, false)) ∨
      q = knock (knock (knock (false, false))) := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  have e : num (false, false) = 1 := rfl
  rcases k a with rfl | rfl | rfl | rfl <;> rcases k b with rfl | rfl | rfl | rfl <;>
    simp only [one, other, a_knock_is_a_quarter_turn, e] <;> ring

end APFSib.Proposition
