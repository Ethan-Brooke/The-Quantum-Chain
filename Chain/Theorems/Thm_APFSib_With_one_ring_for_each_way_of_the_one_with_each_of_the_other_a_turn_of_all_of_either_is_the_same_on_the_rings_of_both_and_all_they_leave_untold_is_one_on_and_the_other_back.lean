/-
name: APFSib_With_one_ring_for_each_way_of_the_one_with_each_of_the_other_a_turn_of_all_of_either_is_the_same_on_the_rings_of_both_and_all_they_leave_untold_is_one_on_and_the_other_back
title: With one ring for each way of the one with each of the other a turn of all of either is the same on the rings of both, and all they leave untold is one on and the other back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, both turn it (Closet sib/Research/Both_turn_it_2026-12-23), 23 December 2026, 15:58 and 16:01. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 ring_0_is_at_rest, one_ring_each, my_turn, your_turn, a_turn_of_either, all_that_is_untold, ones_own_tells: for any number of ways.
note: Which rings there are is put in. That two at one place have them is not shown. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingsOfAGridOfTheWaysOfTwoSides
import Theorems.Thm_APFSib_A_value_of_two_sides_that_goes_to_a_next_stand_with_either_and_changes_at_every_common_knock_is_the_two_stands_taken_together_up_to_its_start_and_which_way_round
import Definitions.Def_APFSib_WhatIsAskedOfAValueOfTwoSides

set_option autoImplicit false

namespace APFSib.TheGrid

open APFSib.Proposition APFSib.PutTogether APFSib.TheCalculussRing APFSib.OnlyOne APFBuilder.TheCommonKnock651

variable {A B : Type} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem ring_0_is_at_rest (x : A → Stand) (y : B → Stand) : filled x y (none, none) = rest := rfl

/-- **1. Each way of mine and each way of yours have one ring in common, and only one.** -/
theorem one_ring_each (k : A) (l : B) (r : Option A × Option B) : (mine k r = true ∧ yours l r = true) ↔ r = (some k, some l) := by
  obtain ⟨a, b⟩ := r; simp [mine, yours]

omit [DecidableEq B] in
/-- **2. A turn of a way of mine is a turn of that way, and the grid stays filled.** -/
theorem my_turn (k : A) (x : A → Stand) (y : B → Stand) : turn (mine k) (filled x y) = filled (Function.update x k (knock (x k))) y := by
  have o : ∀ a b : Stand, knock (on a b) = on (knock a) b := by decide
  funext ⟨a, b⟩
  rw [at_a_ring]
  cases a with
  | none => simp [mine, filled]
  | some a =>
    by_cases h : a = k
    · subst h; simp [mine, filled, o]
    · simp [mine, filled, h]

omit [DecidableEq A] in
/-- and so for yours -/
theorem your_turn (l : B) (x : A → Stand) (y : B → Stand) : turn (yours l) (filled x y) = filled x (Function.update y l (knock (y l))) := by
  have o : ∀ a b : Stand, knock (on a b) = on a (knock b) := by decide
  funext ⟨a, b⟩
  rw [at_a_ring]
  cases b with
  | none => simp [yours, filled]
  | some b =>
    by_cases h : b = l
    · subst h; simp [yours, filled, o]
    · simp [yours, filled, h]

omit [DecidableEq A] [DecidableEq B] in
/-- **3. P10's second sentence, of what they hold together:** all of mine a turn on is all of yours a turn on. -/
theorem a_turn_of_either (x : A → Stand) (y : B → Stand) : both (fun k => knock (x k)) y = both x fun l => knock (y l) :=
  funext fun _ => (by decide : ∀ a b : Stand, on (knock a) b = on a (knock b)) _ _

omit [DecidableEq A] [DecidableEq B] in
/-- **4. And that is all it leaves untold:** two cases leave the same rings together exactly when the one is some turns on throughout and the other as
many back. -/
theorem all_that_is_untold [Nonempty A] [Nonempty B] (x x' : A → Stand) (y y' : B → Stand) :
    both x y = both x' y' ↔ ∃ i, (∀ k, x' k = on i (x k)) ∧ ∀ l, y' l = on (reflected i) (y l) := by
  constructor
  · intro e
    obtain ⟨k₀⟩ := ‹Nonempty A›; obtain ⟨l₀⟩ := ‹Nonempty B›
    have at_ : ∀ k l, on (x k) (y l) = on (x' k) (y' l) := fun k l => congrFun e (k, l)
    have p : ∀ a b c d : Stand, on a c = on b d → d = on (reflected (on b (reflected a))) c := by decide
    have q : ∀ a b c i : Stand, on a c = on b (on (reflected i) c) → b = on i a := by decide
    have back : ∀ l, y' l = on (reflected (on (x' k₀) (reflected (x k₀)))) (y l) := fun l => p _ _ _ _ (at_ k₀ l)
    exact ⟨_, fun k => q _ _ (y l₀) _ (by rw [← back l₀]; exact at_ k l₀), back⟩
  · rintro ⟨i, a, b⟩
    funext r
    show on (x r.1) (y r.2) = on (x' r.1) (y' r.2)
    rw [a, b]
    exact (by decide : ∀ i a b : Stand, on a b = on (on i a) (on (reflected i) b)) _ _ _

omit [DecidableEq A] [DecidableEq B] in
/-- **5. The rings that are one's alone tell the rest.** A ring of mine with none of yours stands as my way stands. -/
theorem ones_own_tells (x : A → Stand) (y : B → Stand) (k : A) : filled x y (some k, none) = x k := by
  have r : ∀ a : Stand, on a rest = a := by decide
  exact r _

end APFSib.TheGrid
