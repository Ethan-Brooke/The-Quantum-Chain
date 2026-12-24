/-
name: APFSib_If_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_then_two_families_of_pairs_stand_alike_on_the_rings_exactly_when_they_have_the_same_number_for_every_pair
title: If each way of the one has a ring with each way of the other then two families of pairs stand alike on the rings exactly when they have the same number for every pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 its_number, his_word, nothing_is_lost, without_it, first_sentence, second_sentence: how many rings a pair has, and where they start, does not matter.
note: That each way has a ring with each is a premise. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldTogetherDrawnOnRingsThatAreBothOfTheirs
import Theorems.Thm_APFSib_With_one_ring_for_each_way_of_the_one_with_each_of_the_other_a_turn_of_all_of_either_is_the_same_on_the_rings_of_both_and_all_they_leave_untold_is_one_on_and_the_other_back
import Definitions.Def_APFSib_TheRingsOfAGridOfTheWaysOfTwoSides

set_option autoImplicit false

namespace APFSib.AtOnePlace

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere

variable {A B ι X : Type} [DecidableEq A] [DecidableEq B] [DecidableEq ι] [Fintype ι]

variable (a : ι → A) (b : ι → B) (q : ι → Stand)

omit [Fintype ι] in
theorem number_sum (S : Finset ι) (f : ι → Family ι) (j : ι) : number (∑ r ∈ S, f r) j = ∑ r ∈ S, number (f r) j := by
  induction S using Finset.induction_on with
  | empty => simp [number_zero]
  | insert r S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, number_add, Pi.add_apply, ih]

omit [Fintype ι] in
theorem number_on_one (P : Family (A × B)) (p : A × B) (c : Stand) (r j : ι) :
    number ((P.filter fun m => m.1 = p).map fun m => (r, on m.2 c)) j = if r = j then num c * number P p else 0 := by
  have m : ∀ x y : Stand, num (on x y) = num x * num y := by decide
  induction P using Multiset.induction_on with
  | empty => simp [number_zero]
  | cons x P ih =>
    obtain ⟨k, y⟩ := x
    by_cases h : k = p
    · rw [Multiset.filter_cons_of_pos (p := fun m : Kind (A × B) => m.1 = p) (a := (k, y)) P h, Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add, number_add, number_add, Pi.add_apply,
        Pi.add_apply, ih, number_one, number_one, m, if_pos h]
      split_ifs <;> ring
    · rw [Multiset.filter_cons_of_neg (p := fun m : Kind (A × B) => m.1 = p) (a := (k, y)) P h, ih, ← Multiset.singleton_add, number_add, Pi.add_apply, number_one, if_neg h, zero_add]

/-- **1. On each such ring stands the number of its pair of ways,** turned by where the ring starts. A count. -/
theorem its_number (P : Family (A × B)) (r : ι) : number (drawn a b q P) r = num (q r) * number P (a r, b r) := by
  rw [drawn, number_sum]
  simp only [number_on_one]
  rw [Finset.sum_ite_eq' Finset.univ r]; simp

/-- **2. The author's word, said of one mark with one, is that each way has a ring with each way.** Whenever the one is here in one way and the other in
one way, something is held together: exactly when every pair of ways has a ring that is both of theirs. -/
theorem his_word (x y : Stand) :
    (∀ k l, drawn a b q (together ({(k, x)} : Family A) ({(l, y)} : Family B)) ≠ 0) ↔ ∀ k l, ∃ r, a r = k ∧ b r = l := by
  have one : ∀ k l, together ({(k, x)} : Family A) ({(l, y)} : Family B) = {((k, l), on x y)} := fun k l => by simp [together]
  constructor
  · intro h k l
    by_contra n
    push Not at n
    refine h k l ?_
    rw [one, drawn]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Multiset.filter_singleton, if_neg, Multiset.empty_eq_zero, Multiset.map_zero]
    exact fun e => n r (Prod.ext_iff.1 e).1.symm (Prod.ext_iff.1 e).2.symm
  · intro h k l e
    obtain ⟨r, rfl, rfl⟩ := h k l
    have z := its_number a b q (together ({(a r, x)} : Family A) ({(b r, y)} : Family B)) r
    rw [e, number_zero, one, number_one, if_pos rfl] at z
    have d : ∀ c s : Stand, (0 : GaussianInt) ≠ num c * num s := by decide
    exact d _ _ z

/-- **3. Then nothing of the pairs is lost, sums and all.** With a ring for each pair of ways, two families of pairs stand alike on the rings exactly
when they have the same number for every pair. How many rings a pair has, and where they start, does not matter. -/
theorem nothing_is_lost (w : ∀ k l, ∃ r, a r = k ∧ b r = l) (P P' : Family (A × B)) :
    number (drawn a b q P) = number (drawn a b q P') ↔ number P = number P' := by
  have d : ∀ c : Stand, num c ≠ 0 := by decide
  constructor
  · intro e
    funext ⟨k, l⟩
    obtain ⟨r, rfl, rfl⟩ := w k l
    have z := congrFun e r
    rw [its_number, its_number] at z
    exact mul_left_cancel₀ (d _) z
  · intro e; funext r; rw [its_number, its_number, e]

omit [DecidableEq ι] in
/-- **4. And without it something is.** If one pair of ways has no ring, the one here in that way and the other in that way hold nothing together. -/
theorem without_it (k : A) (l : B) (n : ∀ r, ¬ (a r = k ∧ b r = l)) (y : Stand) :
    drawn a b q {((k, l), y)} = drawn a b q 0 ∧ number ({((k, l), y)} : Family (A × B)) ≠ number (0 : Family (A × B)) := by
  constructor
  · rw [drawn, drawn]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Multiset.filter_singleton, if_neg, Multiset.empty_eq_zero, Multiset.filter_zero]
    exact fun e => n r ⟨(Prod.ext_iff.1 e).1.symm, (Prod.ext_iff.1 e).2.symm⟩
  · intro e
    have z := congrFun e (k, l)
    rw [number_one, if_pos rfl, number_zero] at z
    exact (by decide : ∀ s : Stand, num s ≠ 0) _ z

/-- **5. P10's first sentence.** If neither family is recorded, whatever is read of what they hold together goes by the pairs of their two numbers, and by
nothing more; and with a ring for each pair of ways, the pairs are all there. -/
theorem first_sentence [Fintype A] (w : ∀ k l, ∃ r, a r = k ∧ b r = l) (s s' : Family A) (t t' : Family B) :
    (number (drawn a b q (together s t)) = number (drawn a b q (together s' t')) ↔ ∀ k l, number s k * number t l = number s' k * number t' l) ∧
    ∀ R : Family ι → X, (∀ t, OnlyThrough fun s => R (drawn a b q (together s t))) → (∀ s, OnlyThrough fun t => R (drawn a b q (together s t))) →
      (∀ k l, number s k * number t l = number s' k * number t' l) → R (drawn a b q (together s t)) = R (drawn a b q (together s' t')) := by
  refine ⟨?_, fun R u v e => from_each_alone (fun P => R (drawn a b q P)) u v s s' t t' e⟩
  rw [nothing_is_lost a b q w]
  constructor
  · intro e k l; rw [← Nowhere.its_number, ← Nowhere.its_number, e]
  · intro e; funext ⟨k, l⟩; rw [Nowhere.its_number, Nowhere.its_number, e]

omit [DecidableEq ι] in
/-- **6. P10's second sentence.** A turn of either is the same turn of what they hold together, on every such ring, whatever rings there are. -/
theorem second_sentence (s : Family A) (t : Family B) : drawn a b q (together (stepped s) t) = drawn a b q (together s (stepped t)) := by
  rw [one_turn]

end APFSib.AtOnePlace
