/-
name: APFSib_one_step_of_the_first_takes_its_own_two_marks_and_what_the_second_has_left_on_its_strip_by_the_same_round_while_the_second_stays
title: One step of the first takes its own two marks, and what the second has left on its strip, by the same round, while the second stays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 20:22 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A knock of any held drawing is one round of the strip on its two sides: the two go into each other, one crossed.
 2. A drawing's number is its first side, with its second a quarter turn on.
 3. One step of the first takes its own two marks by the round, and what the second has left there by the same round, with the
    second met again.
 4. After one whole round what is left there is the product, up to one fixed number.
note: The author, 20:20: "sounds like the strip", a view. That what has crossed is on the first's strip is the reading, and is not derived. The carrying is then the first's own step, and no second act. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoSidesOfADrawingOnAStrip
import Theorems.Thm_APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks

set_option autoImplicit false

namespace APFSib.OnTheFirstsStrip

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

theorem sides_add (x y : FamilyN 1) : sides (x ++ y) = sides x + sides y := by
  simp [sides, List.map_append, List.sum_append]

/-- **A knock is one round of the strip,** for any held drawing on it. -/
theorem a_knock_is_the_round {y : FamilyN 1} (h : settled y) : sides (advance y) = APFOccupant.StripForm.round (sides y) := by
  induction y with
  | nil => simp [sides, advance, APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter]
  | cons d y ih =>
    have hd : ∀ k, held (d k) := h d (List.mem_cons_self ..)
    have i := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨m1, _, _, _⟩ := four_moments d hd
    have m7 : (knockCtx d 0).2 7 = (d 0).2 3 := (lag (d 0) (hd 0)).2
    have e1 : sides (d :: y) = sides [d] + sides y := sides_add [d] y
    have e2 : sides (advance (d :: y)) = sides [knockCtx d] + sides (advance y) := sides_add [knockCtx d] (advance y)
    have m1' : sign ((knockCtx d 0).2 3) = -sign ((d 0).2 7) := m1
    rw [e2, i, e1]
    simp only [sides, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, m1', m7,
      APFOccupant.StripForm.round, APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add]
    constructor
    · ring
    · trivial

/-- The number of a drawing is its first side with its second a quarter turn on. -/
theorem the_number_of_the_sides (y : FamilyN 1) : reading y 0 = (sides y).1 + (sides y).2 * quarter := by
  induction y with
  | nil => rw [of_nothing]; simp [sides]
  | cons d y ih =>
    have e1 : sides (d :: y) = sides [d] + sides y := sides_add [d] y
    have e2 : reading (d :: y) 0 = reading [d] 0 + reading y 0 := add [d] y
    rw [e2, ih, e1, marks]; simp [sides]; ring

/-- **One step of the first does both.** Its own two marks go by the round, and what the second has left on its strip goes by
the same round, with the second met again. -/
theorem one_step_of_the_first (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    sides [at_ (n + 1) c] = APFOccupant.StripForm.round (sides [at_ n c]) ∧
      sides (inside c s (n + 1)) =
        APFOccupant.StripForm.round (sides (inside c s n)) + sides (arm ((at_ n c 0).2 3) s) := by
  constructor
  · have e : at_ (n + 1) c = knockCtx (at_ n c) := Function.iterate_succ_apply' _ _ _
    have hs : settled [at_ n c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact at_held c hc n
    rw [e]; exact a_knock_is_the_round hs
  · change sides (advance (inside c s n) ++ _) = _
    rw [sides_add, a_knock_is_the_round (inside_is_held c h n)]

/-- **After one whole round of the first's strip** what the second has left on it is the product, up to one fixed number. -/
theorem after_one_round (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) :
    (sides (inside c s 4)).1 + (sides (inside c s 4)).2 * quarter =
      (2 * quarter ^ 3) * (reading [c] 0 * reading s 0) := by
  rw [← the_number_of_the_sides, one_round_inside, only_the_carried_steps c hc h, now c hc]; ring

end APFSib.OnTheFirstsStrip
