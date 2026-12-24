/-
name: APFAuditor_With_those_checks_the_answer_is_a_sum_over_pairs_of_labels_of_products_of_two_numbers_a_turn_of_either_is_the_same_and_two_collisions_with_an_empty_seat_leave_nothing
title: With those checks the answer is a sum over pairs of labels of products of two numbers, a turn of either is the same, and two collisions with an empty seat leave nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 302 (Closet auditor/302), 23 December 2026, 14:23, her answer to Sib 673 and builder 647 and 648. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. expand, turns, fromCuts: the first two, in any group where things add, with no condition on doubling.
 2. twoCollisions: if both cancellations are had by reading as an empty seat, the answer is nothing throughout.
note: That such a reading is had on an actual preparation is not shown. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_Both_family_laws_of_such_a_reading_come_down_to_addition_on_the_left_addition_on_the_right_with_one_mark_on_the_left_and_two_cancellations_for_each_pair_of_labels
import Definitions.Def_APFAuditor_AdditionOnTheRightWithOneMarkOnTheLeftAndTwoCancellations

set_option autoImplicit false

namespace APFAuditor.Pair302

open APFSib.HoldTogether APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether

open APFAuditor.Cuts302

variable {V₀ V₁ G : Type} [AddCommGroup G] [Fintype V₀] [Fintype V₁]
  [DecidableEq V₀] [DecidableEq V₁]

theorem expand (J : Family V₀ → Family V₁ → G) (a : ReadsEach J) (h : OfWhatTheyHoldTogether J)
    (s : Family V₀) (t : Family V₁) : J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)}) := by
  have sh := nothing_tells_which J h
  have e := read_off_the_number (fun s => J s t) (a.one t) s
  rw [show J s t = _ from e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e₀ := read_off_the_number (J {(k, (false, false))}) (a.other _) t
  have e₁ := read_off_the_number (J {(k, (true, false))}) (a.other _) t
  show (number s k).re • J {(k, (false, false))} t + (number s k).im • J {(k, (true, false))} t = _
  rw [e₀, e₁, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have c₁ : J {(k, (false, false))} {(l, (true, false))} = J {(k, (true, false))} {(l, rest)} := (sh k l rest rest).symm
  have c₂ : J {(k, (true, false))} {(l, (true, false))} = -J {(k, rest)} {(l, rest)} :=
    (sh k l (true, false) rest).symm.trans (neg_eq_of_add_eq_zero_right (one_and_its_reverse (a.one {(l, rest)}) k rest)).symm
  rw [c₁, c₂]
  show (number s k).re • ((number t l).re • J {(k, rest)} {(l, rest)} + _) + (number s k).im • ((number t l).re • _ + _) = _
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  module

/-- Same turn and sign of the double turn. -/
theorem turns (J : Family V₀ → Family V₁ → G) (a : ReadsEach J) (h : OfWhatTheyHoldTogether J)
    (s : Family V₀) (t : Family V₁) : J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t := by
  have e := expand J a h
  constructor
  · rw [e, e]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [its_number_turns, its_number_turns, show I * number s k * number t l = number s k * (I * number t l) by ring]
  · rw [e, e, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have II : I * I = -1 := by decide
    rw [its_number_turns, its_number_turns, show I * number s k * (I * number t l) = -(number s k * number t l) by
      linear_combination (number s k * number t l) * II, Zsqrtd.re_neg, Zsqrtd.im_neg]
    module

theorem fromCuts (J : Family V₀ → Family V₁ → G) (T : OfWhatTheyHoldTogether J)
    (left : ∀ t, Sums fun s => J s t) (single : Singles J) (zero : TwoZeros J) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t := by
  have a := (cutIff J T).2 ⟨left,single,zero⟩
  exact ⟨expand J a T,turns J a T⟩

/-- A meeting with opposite and a vacancy at each of the two independent
phases kills the entire paired answer. Each collision must be proved. -/
theorem twoCollisions (J : Family V₀ → Family V₁ → G) (C : ReadsEach J)
    (T : OfWhatTheyHoldTogether J)
    (blank : ∀ k l, J {(k, rest)} {(l, reverse rest)} = J 0 0 ∧
      J {(k, knock rest)} {(l, reverse rest)} = J 0 0) (s : Family V₀) (t : Family V₁) :
    J s t = 0 := by
  rw [expand J C T]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  have first := lostChannel J C k l rest rest (blank k l).1
  have second : J {(k,(true,false))} {(l,rest)} = 0 :=
    lostChannel J C k l (knock rest) rest (blank k l).2
  rw [first,second,smul_zero,smul_zero,zero_add]

end APFAuditor.Pair302
