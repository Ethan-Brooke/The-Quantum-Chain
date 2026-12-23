/-
name: APFBuilder_where_two_paths_meet_what_two_hold_is_the_sum_exactly_when_which_goes_on_as_which_is_not_in_it_and_one_sign_for_every_meeting_does_not_help_the_difference
title: Where two paths meet, what two hold is the sum exactly when which goes on as which is not in it, and one sign for every meeting does not help the difference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. where_two_paths_meet: let what two hold be joint. It is the sum exactly when a change of tails at a meeting leaves it as it was.
 2. one_change_is_none: a change that is one and the same at every meeting is no change.
 3. the_difference_tells: where one goes on by a hop more than the other, a change of tails turns the difference right over.
note: It is said of hops and turns only, and not of the ways the two are at. That which of the two goes on as which is no fact of the place is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ATailsChangeWhereTwoPathsMeet
import Theorems.Thm_APFBuilder_what_two_hold_is_the_difference_when_their_paths_are_read_as_two_open_to_one_and_the_sum_when_read_as_two_taken_so_the_installed_sentence_asks_whether_hops_say_whose
import Definitions.Def_APFBuilder_TwoPathsOfHopsOpenToOneOccupantOrTakenOneByEachOfTwo

set_option autoImplicit false

namespace APFBuilder.WhereTwoPathsMeet

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.TakenAndOpen

variable {m n : ℕ} {X : Type*}

theorem came_nil : (came [] [] : Turns m n) = 0 := Prod.ext (funext fun _ => by simp [came, turn]) (funext fun _ => by simp [came, turn])

/-- **1. It is the sum exactly.** Let what two hold be joint. When two paths meet and which of them goes on as which is not in what they hold,
they hold the sum, and only then. -/
theorem where_two_paths_meet [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : IsSum r ↔ TailsMayBeChanged r := by
  constructor
  · intro s x p p' q q'
    refine ((the_fork_is_open_against_taken r h).2.1 s) x _ _ _ _ ?_
    have a : (p ++ p' ++ (q ++ q')).Perm (p ++ q' ++ (q ++ p')) := by
      rw [List.perm_iff_count]; intro b; simp only [List.count_append]; omega
    exact a
  · intro t
    refine (the_pass_decides r h).1.2 fun x => ?_
    have := t (x - one₂) [] [true] [] []
    have a : x - one₂ + (came ([] ++ [true]) ([] ++ []) : Turns m n) = x + pass := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show x.1 i - 0 + turn [true] = x.1 i + (1 - 0); simp [turn]
      · show x.2 j - 1 + turn [] = x.2 j + (0 - 1); simp [turn]; ring
    have b : x - one₂ + (came ([] ++ []) ([] ++ [true]) : Turns m n) = x := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show x.1 i - 0 + turn [] = x.1 i; simp [turn]
      · show x.2 j - 1 + turn [true] = x.2 j; simp [turn]
    rwa [a, b] at this

/-- **2. One sign for every meeting does not help the difference.** If the change is one and the same at every meeting, it is no change. -/
theorem one_change_is_none (r : Turns m n → X) (e : Turns m n) (t : TailsUpToOneChange r e) :
    (∀ x, held r (x + e) = held r x) ∧ TailsMayBeChanged r := by
  have z : ∀ x, held r (x + e) = held r x := fun x => by
    have := t x [] [] [] []
    rw [List.append_nil, came_nil, add_zero] at this; exact this.symm
  exact ⟨z, fun x p p' q q' => (t x p p' q q').trans (z _)⟩

/-- **3. The difference tells them apart.** If one of the two goes on by one hop more than the other, a change of tails turns the difference
right over. -/
theorem the_difference_tells (r : Turns m n → X) (d : IsDifference r) (x : Turns m n) (p q : List Bool) :
    held r (x + came (p ++ [true]) (q ++ [])) = held r (x + came (p ++ []) (q ++ [true]) + (one₁ + one₁)) := by
  refine (d _ _).2 fun i j => ?_
  show x.1 i + turn (p ++ [true]) - (x.2 j + turn (q ++ [])) = x.1 i + turn (p ++ []) + (1 + 1) - (x.2 j + turn (q ++ [true]) + (0 + 0))
  simp only [turn_append]
  simp [turn]; ring

end APFBuilder.WhereTwoPathsMeet
