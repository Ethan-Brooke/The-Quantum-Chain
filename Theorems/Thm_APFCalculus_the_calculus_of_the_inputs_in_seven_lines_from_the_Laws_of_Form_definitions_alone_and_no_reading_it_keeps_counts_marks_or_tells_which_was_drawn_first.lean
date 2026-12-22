/-
name: APFCalculus_the_calculus_of_the_inputs_in_seven_lines_from_the_Laws_of_Form_definitions_alone_and_no_reading_it_keeps_counts_marks_or_tells_which_was_drawn_first
title: The calculus of the inputs in seven lines, from the Laws of Form definitions alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21, to session EthanBrooke-01WrrBvu: 16:42, "I think we have to let the calculus unfold as
 part of the logic, unpack it and weave it in where it belongs"; 16:50, "Yes", to "Does the algebra line stay?".
 G. Spencer-Brown, Laws of Form, as typed in the archive's definitions. PROPOSED_DIFF version 9, lines C1 to C7.
status: PROVED (standard axioms). The seven lines are PROPOSED wordings of the calculus, shown and not counted.
statement: in words.
 C1. The mark, and the forms marks make: the definition of Form. Nothing to prove.
 C2. A call made again is the call: any number of marks side by side have the value of one mark. So no reading that
    calculation keeps, whatever its values, counts marks.
 C3. A crossing made again is no crossing. Every form is marked or unmarked, and none is both.
 C4. A mark that takes its own outside for its inside rests on neither side, and is crossed at every step.
 C5. Where sides are left open, the algebra makes two forms equal exactly when they read alike however those sides are
    taken (the archive's completeness theorem, cited).
 C6. The ring of eight marks, settled, turns a quarter at each crossing of what it is given: it settles again, done
    twice it is not back, and done four times it is.
 C7. Marks side by side stand in no order. So no reading that calculation keeps, whatever its values, tells which of two
    was drawn first.
note: What it shows. The seven lines are the calculus and nothing more: only the Laws of Form definitions and two
 theorems about them are imported, and no input, world or reading of the framework. It marks where the calculus stops:
 counting marks (epsilon for each record; marks of one kind add) and an order (the occupant's one orientation) are not
 in it, and are the inputs' own. WHAT IT DOES NOT SHOW. That a record is a mark, that anything re-enters, that a step
 is time, that a context is held rings: those are sentences of the inputs. That the words of the seven lines are the
 book's: they are drafts for the author.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Definitions.Def_APFCalculus_ARowOfMarksTheRingOfEightMarksAndItsTurnWhenWhatItIsGivenIsCrossed
import Theorems.Thm_LawsOfForm_the_primary_algebra_is_complete_two_expressions_are_equal_in_it_exactly_when_they_read_alike_at_every_valuation_the_archives_proof_carried_in_under_call_38
import Theorems.Thm_LawsOfForm_every_form_calculates_to_the_mark_or_the_void_so_its_value_is_forced_by_the_two_initials_up_to_which_side_is_called_marked_and_nor2_settle_and_eval_follow

set_option autoImplicit false

namespace APFCalculus
open LawsOfForm

/-- C2. Calling. A call made again is the call. -/
theorem a_call_made_again_is_the_call (x : Form) : Calculates (.beside marked (.beside marked x)) (.beside marked x) :=
  .trans (.symm (.simplify (.arrangement (.assoc _ _ _)))) (.simplify (.left x .number))

/-- C2. Any number of marks side by side have the value of one. -/
theorem marks_side_by_side_have_the_value_of_one_mark : ∀ n, Calculates (row n) marked
  | 0 => .simplify (.refl _)
  | 0 + 1 => .simplify .number
  | n + 2 => .trans (a_call_made_again_is_the_call (row n)) (marks_side_by_side_have_the_value_of_one_mark (n + 1))

/-- So no reading that calculation keeps, in whatever values, counts marks. -/
theorem no_reading_the_calculus_keeps_counts_marks {V : Type*} (v : Form → V) (hv : ∀ a b, Calculates a b → v a = v b) (n : Nat) :
    v (row n) = v marked := hv _ _ (marks_side_by_side_have_the_value_of_one_mark n)

/-- C3. Crossing. A crossing made again is no crossing: any form crossed twice is the form. -/
theorem a_crossing_made_again_is_no_crossing (x : Form) : Calculates (.cross (.cross x)) x := by
  have h := LawsOfForm.TheValueForced.every_form_simplifies_to_the_mark_or_the_void_as_its_value_says
  have e : value (.cross (.cross x)) = value x := by simp [value]
  refine .trans (.simplify (h _)) ?_
  rw [e]
  exact .symm (.simplify (h x))

/-- C3. So a form is marked or unmarked. -/
theorem every_form_is_marked_or_unmarked (x : Form) : Calculates x marked ∨ Calculates x .blank := by
  have h := LawsOfForm.TheValueForced.every_form_simplifies_to_the_mark_or_the_void_as_its_value_says x
  cases hv : value x with
  | true => left; rw [hv] at h; exact .simplify h
  | false => right; rw [hv] at h; exact .simplify h

/-- C3. And not both. -/
theorem no_form_is_both : ¬ Calculates marked .blank := fun h => by
  have := LawsOfForm.TheValueForced.two_forms_that_calculate_to_each_other_have_one_value h
  simp [value, marked] at this

/-- C5. Where sides are left open, two forms are equal exactly when they read alike however those sides are taken. -/
theorem where_sides_are_left_open_forms_are_equal_exactly_when_they_read_alike (a b : Expr) : Algebra a b ↔ ∀ ρ : Nat → Bool, eval ρ a = eval ρ b :=
  LawsOfForm.algebraic_completeness a b

/-- C4. A mark that takes its own outside for its inside rests on neither side. -/
theorem a_mark_that_takes_its_outside_for_its_inside_rests_on_neither_side : ¬ ∃ x : Form, value (.cross x) = value x := by
  rintro ⟨x, h⟩
  simp [value] at h

/-- C4. At every step it is crossed: a run in which each side is the outside of a mark round the one before turns over
at every step, and is back every second step. -/
theorem a_mark_that_re_enters_is_crossed_at_every_step (w : Nat → Bool) (h : ∀ t, w (t + 1) = value (.cross (normal (w t)))) (t : Nat) :
    w (t + 1) ≠ w t ∧ w (t + 2) = w t := by
  have e : ∀ t, w (t + 1) = !(w t) := fun t => by rw [h t]; cases w t <;> rfl
  constructor
  · rw [e]; cases w t <;> decide
  · rw [e, e, Bool.not_not]

theorem every_state_is_a_ring_of_eight_sides (s : Fin 8 → Bool) : s = ring (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) := by
  funext i; fin_cases i <;> rfl

/-- C6. Settled, the ring turns a quarter at each crossing of what it is given: it settles again, twice is not where it
began, and four times is. -/
theorem settled_the_ring_turns_a_quarter_at_each_crossing : ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
    eightStep (!a) (turn (a, s)).2 = (turn (a, s)).2 ∧ (turn (turn (a, s))).2 ≠ s ∧
      turn (turn (turn (turn (a, s)))) = (a, s) := by
  intro a s
  rw [every_state_is_a_ring_of_eight_sides s]
  generalize s 0 = b₀; generalize s 1 = b₁; generalize s 2 = b₂; generalize s 3 = b₃
  generalize s 4 = b₄; generalize s 5 = b₅; generalize s 6 = b₆; generalize s 7 = b₇
  revert a b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

/-- C7. Marks drawn side by side stand in no order. -/
theorem marks_side_by_side_stand_in_no_order (a b : Form) : Calculates (.beside a b) (.beside b a) := .simplify (.arrangement (.comm a b))

/-- So no reading that calculation keeps, in whatever values, tells which of two was drawn first. -/
theorem no_reading_the_calculus_keeps_tells_which_was_drawn_first {V : Type*} (v : Form → V) (hv : ∀ a b, Calculates a b → v a = v b) (a b : Form) :
    v (.beside a b) = v (.beside b a) := hv _ _ (marks_side_by_side_stand_in_no_order a b)

end APFCalculus
