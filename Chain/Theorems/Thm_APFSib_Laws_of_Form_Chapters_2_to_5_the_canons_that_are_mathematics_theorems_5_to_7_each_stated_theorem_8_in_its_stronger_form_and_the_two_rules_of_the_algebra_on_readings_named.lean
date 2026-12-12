/-
APF Foundation Ledger — theorem node (Sib, 2026-12-06; master header 2026-12-10; not gated, not reviewed)
name: APFSib_Laws_of_Form_Chapters_2_to_5_the_canons_that_are_mathematics_theorems_5_to_7_each_stated_theorem_8_in_its_stronger_form_and_the_two_rules_of_the_algebra_on_readings_named
title: Laws of Form, Chapters 2 to 5: the canons that are mathematics, each of the procedural theorems 5 to 7
 stated, the eighth in its stronger form, and the two rules of the algebra. On readings named
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 10:19 Pacific: "do 12 then continue into the
 rest of the book - lets get it 100% into lean." And 10:34: "include tier 3 - lets tie it all together".
 Directions; not rulings. The source: G. Spencer-Brown, Laws of Form, Julian Press 1972, the author's copy
 (sha256 1d1112350b9cf616a52bd406284f05a7fa8efe54dab6cbd37b21c005ba3928eb). Read by this seat: printed
 pages 3 to 11 and 25 to 27 and the notes on pages 85 to 87, in the archive's text of them; the sixth
 canon's passage on page 15, in that text; pages 20 to 22 and the two displayed forms of the note on page
 86, from the page images. Not read for this file: the rest of Chapter 4. ON FILE AND FOUND BY THE LOOKS.
 The archive's full-book series
 (Prove2Me, LawsOfForm, BookSeries), built a second time at this seat today: its first mission proves the
 first four of the chapter's results and that a calculation joins two forms exactly when they have one
 value, and keeps the fifth to seventh under that one statement; its second proves the eighth in the weaker
 form and the ninth; its coverage page keeps the canons and rules as context. The builder's file on the
 value forced (in this tree). Imported: that file; the archive's definitions, byte for byte; the series' own
 proved file for the completeness of the algebra (sha256 begins 132f0838), carried in unchanged; and this
 seat's count of crosses.
status: PROVED, on six readings named here. (R1) To change an arrangement for an equivalent one in any
 expression is to change it under a cross, or beside any form on either side; every place of an expression
 is reached by these. (R2) The simple expressions are the mark and the void. (R3) A step is toward
 simplicity when it adds no cross. (R4) An expression shows a dominant value in a space when some part of
 it standing there has the marked value. (R5) The eighth result in its stronger form is as the note on
 page 86 writes it: beside the crossed copy and the copy there may stand anything. (R6) An appearance of an
 expression in another is a place in it, as the archive's contexts with one place; every token of a
 variable replaced is the archive's replacing of a variable. One definition is added, in its own file: the
 count of crosses.
statement: in words.
 1. Third canon. Two forms that calculate to each other still do under a cross and beside any form on
    either side.
 2. Fourth canon. A form simplifies to the mark exactly when its value is marked, and to the void exactly
    when it is not. So every form has exactly one simple expression it simplifies to, and its value is that
    one's.
 3. Fifth canon. Each of the two primitive equations is a step in either direction. Control: a simplifying
    step never adds a cross, so the two steps back are not simplifying steps.
 4. Sixth canon. Side by side, the marked value dominates; under a cross a value is turned over; the void
    is unmarked.
 5. Result 5. A form calculates to itself.
 6. Result 6. Two forms of one value simplify to one and the same simple expression.
 7. Result 7. Two forms that calculate to a third calculate to each other.
 8. Results 5 to 7 together: two forms calculate to each other exactly when they have one value.
 9. Result 8 in its stronger form, for forms and as a consequence in the algebra.
 10. Rule 1. In the algebra an expression may be changed for an equal one at any place of any expression.
 11. Rule 2. In the algebra an equation stays one when every token of a variable is replaced by any
    expression.
note: What is not typed, and why. The first canon (a sign is used only as allowed) and the second (several
 injunctions drawn into one) are conventions on signs and names, and make no claim of mathematics; in Lean
 the first is how every inductive definition is read. So are the general sentences after the fifth canon, on
 reference and awareness. The namings of Chapter 2 and the initials of Chapters 3 and 5 are the archive's
 definitions and their constructors, and are not statements. Rule 2 is typed for a variable of literal form,
 as the text uses it; the wider licence the rule's wording grants, a variable expression not of literal
 form, is not typed. Statement 2 is existence and uniqueness of a reachable simple expression: every form simplifies to the
 mark or the void, and to exactly one of them. It is not the sentence after the fourth canon read as
 termination: that every way of simplifying an arrangement ends, and ends there, is not typed (Auditor 063;
 header narrowed 2026-12-11, proofs unchanged).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheNumberOfCrossesInAFormOfLawsOfForm
import Definitions.Def_LawsOfForm_Canonical
import Theorems.Thm_LawsOfForm_every_form_calculates_to_the_mark_or_the_void_so_its_value_is_forced_by_the_two_initials_up_to_which_side_is_called_marked_and_nor2_settle_and_eval_follow
import Theorems.Thm_LawsOfForm_the_primary_algebra_is_complete_two_expressions_are_equal_in_it_exactly_when_they_read_alike_at_every_valuation_the_archives_proof_carried_in_under_call_38

set_option autoImplicit false

namespace APFSib.LawsOfFormChapters2To5

open LawsOfForm LawsOfForm.TheValueForced APFSib.LawsOfFormCount

/-- **1. Third canon, the convention of substitution.** Two forms that calculate to each other still do under
a cross and beside any form on either side. -/
theorem canon_3_two_forms_that_calculate_to_each_other_still_do_under_a_cross_and_beside_any_form_on_either_side
    {a b : Form} (h : Calculates a b) :
    Calculates (Form.cross a) (Form.cross b) ∧ (∀ c : Form, Calculates (Form.beside a c) (Form.beside b c)) ∧
      ∀ c : Form, Calculates (Form.beside c a) (Form.beside c b) := by
  induction h with
  | simplify h =>
    exact ⟨.simplify (.cross h), fun c => .simplify (.left c h), fun c => .simplify (.right c h)⟩
  | symm _ ih => exact ⟨.symm ih.1, fun c => .symm (ih.2.1 c), fun c => .symm (ih.2.2 c)⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨.trans ih1.1 ih2.1, fun c => .trans (ih1.2.1 c) (ih2.2.1 c),
      fun c => .trans (ih1.2.2 c) (ih2.2.2 c)⟩

/-- **2a. Fourth canon, the hypothesis of simplification.** A form simplifies to the mark exactly when its
value is marked, and to the void exactly when it is not. -/
theorem canon_4_a_form_simplifies_to_the_mark_or_to_the_void_exactly_as_its_value_says (a : Form) (u : Bool) :
    Simplifies a (normal u) ↔ value a = u := by
  constructor
  · intro h
    exact (a_form_and_what_it_simplifies_to_have_one_value h).trans
      (the_mark_reads_marked_and_the_void_reads_unmarked u)
  · intro h
    rw [← h]
    exact every_form_simplifies_to_the_mark_or_the_void_as_its_value_says a

/-- **2b.** Every form has exactly one simple expression it simplifies to. -/
theorem canon_4_every_form_has_exactly_one_simple_expression_it_simplifies_to (a : Form) :
    ∃! u : Bool, Simplifies a (normal u) :=
  ⟨value a, every_form_simplifies_to_the_mark_or_the_void_as_its_value_says a, fun u hu =>
    ((canon_4_a_form_simplifies_to_the_mark_or_to_the_void_exactly_as_its_value_says a u).1 hu).symm⟩

/-- **3a. Fifth canon, the expansion of reference.** Each of the two primitive equations is a step in either
direction: two marks to one and one to two; a mark crossed to nothing and nothing to a mark crossed. -/
theorem canon_5_each_of_the_two_primitive_equations_is_a_step_in_either_direction :
    Calculates (Form.beside marked marked) marked ∧ Calculates marked (Form.beside marked marked) ∧
      Calculates (Form.cross marked) Form.blank ∧ Calculates Form.blank (Form.cross marked) :=
  ⟨.simplify .number, .symm (.simplify .number), .simplify .order, .symm (.simplify .order)⟩

/-- Two arrangements of one form have the same number of crosses. -/
theorem two_arrangements_of_one_form_have_the_same_number_of_crosses {a b : Form} (h : ArrangementEq a b) :
    crosses a = crosses b := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | assoc a b c => simp only [crosses]; omega
  | comm a b => simp only [crosses]; omega
  | unit a => simp only [crosses]; omega
  | cross _ ih => simp only [crosses]; omega
  | left c _ ih => simp only [crosses]; omega
  | right a _ ih => simp only [crosses]; omega

/-- **3b. A simplifying step never adds a cross.** -/
theorem canon_5_a_simplifying_step_never_adds_a_cross {a b : Form} (h : Simplifies a b) :
    crosses b ≤ crosses a := by
  induction h with
  | refl a => exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih2 ih1
  | arrangement h => exact Nat.le_of_eq (two_arrangements_of_one_form_have_the_same_number_of_crosses h).symm
  | number => decide
  | order => decide
  | cross _ ih => simp only [crosses]; omega
  | left c _ ih => simp only [crosses]; omega
  | right a _ ih => simp only [crosses]; omega

/-- **3c. Control: the two steps back are not simplifying steps.** One mark does not simplify to two, and
nothing does not simplify to a mark crossed. -/
theorem canon_5_control_the_two_steps_back_are_not_simplifying_steps :
    ¬ Simplifies marked (Form.beside marked marked) ∧ ¬ Simplifies Form.blank (Form.cross marked) :=
  ⟨fun h => absurd (canon_5_a_simplifying_step_never_adds_a_cross h) (by decide),
    fun h => absurd (canon_5_a_simplifying_step_never_adds_a_cross h) (by decide)⟩

/-- **4. Sixth canon, the rule of dominance.** Side by side, the marked value dominates; under a cross a
value is turned over; the void is unmarked. -/
theorem canon_6_side_by_side_the_marked_value_dominates_under_a_cross_a_value_is_turned_over_and_the_void_is_unmarked
    (a b : Form) :
    (value (Form.beside a b) = true ↔ value a = true ∨ value b = true) ∧
      (value (Form.cross a) = true ↔ value a = false) ∧ value Form.blank = false := by
  refine ⟨?_, ?_, rfl⟩
  · show (value a || value b) = true ↔ value a = true ∨ value b = true
    cases value a <;> cases value b <;> simp
  · show (!value a) = true ↔ value a = false
    cases value a <;> simp

/-- **5. Result 5, identity.** A form calculates to itself. -/
theorem result_5_a_form_calculates_to_itself (a : Form) : Calculates a a :=
  .simplify (.refl a)

/-- **6. Result 6, value.** Two forms of one value simplify to one and the same simple expression. -/
theorem result_6_two_forms_of_one_value_simplify_to_one_and_the_same_simple_expression {a b : Form}
    (h : value a = value b) :
    ∃ v : Form, (v = Form.blank ∨ v = marked) ∧ Simplifies a v ∧ Simplifies b v := by
  refine ⟨normal (value a), ?_, every_form_simplifies_to_the_mark_or_the_void_as_its_value_says a, ?_⟩
  · cases value a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [h]
    exact every_form_simplifies_to_the_mark_or_the_void_as_its_value_says b

/-- **7. Result 7, consequence.** Two forms that calculate to a third calculate to each other. -/
theorem result_7_two_forms_that_calculate_to_a_third_calculate_to_each_other {a b v : Form}
    (ha : Calculates a v) (hb : Calculates b v) : Calculates a b :=
  .trans ha (.symm hb)

/-- **8. Results 5 to 7 together.** Two forms calculate to each other exactly when they have one value. -/
theorem two_forms_calculate_to_each_other_exactly_when_they_have_one_value (a b : Form) :
    Calculates a b ↔ value a = value b := by
  constructor
  · exact two_forms_that_calculate_to_each_other_have_one_value
  · intro h
    obtain ⟨v, -, hav, hbv⟩ := result_6_two_forms_of_one_value_simplify_to_one_and_the_same_simple_expression h
    exact result_7_two_forms_that_calculate_to_a_third_calculate_to_each_other (.simplify hav) (.simplify hbv)

/-- **9a. Result 8 in its stronger form, for forms.** A cross over a crossed copy, the copy, and anything
else, calculates to nothing. -/
theorem result_8_in_its_stronger_form_a_cross_over_a_crossed_copy_the_copy_and_anything_else_calculates_to_nothing
    (p q : Form) :
    Calculates (Form.cross (Form.beside (Form.beside (Form.cross p) p) q)) Form.blank := by
  rw [two_forms_calculate_to_each_other_exactly_when_they_have_one_value]
  show (!((!value p || value p) || value q)) = false
  cases value p <;> cases value q <;> rfl

/-- **9b. Result 8 in its stronger form is a consequence in the algebra.** -/
theorem result_8_in_its_stronger_form_is_a_consequence_in_the_algebra (p q : Expr) :
    Algebra (Expr.cross (Expr.beside (Expr.beside (Expr.cross p) p) q)) Expr.blank := by
  apply (LawsOfForm.algebraic_completeness _ _).2
  intro ρ
  show (!((!eval ρ p || eval ρ p) || eval ρ q)) = false
  cases eval ρ p <;> cases eval ρ q <;> rfl

/-- **10. Rule 1, substitution.** In the algebra an expression may be changed for an equal one at any place
of any expression. -/
theorem rule_1_an_expression_may_be_changed_for_an_equal_one_at_any_place_of_any_expression {e f : Expr}
    (h : Algebra e f) (place : ExprContext) : Algebra (fill place e) (fill place f) := by
  induction place with
  | hole => exact h
  | cross c ih => exact AlgebraBy.cross ih
  | left c b ih => exact AlgebraBy.left b ih
  | right b c ih => exact AlgebraBy.right b ih

/-- **11. Rule 2, replacement.** In the algebra an equation stays one when every token of a variable is
replaced by any expression. -/
theorem rule_2_an_equation_stays_one_when_every_token_of_a_variable_is_replaced_by_any_expression {e f : Expr}
    (h : Algebra e f) (x : Nat) (w : Expr) : Algebra (replaceVar x w e) (replaceVar x w f) :=
  AlgebraBy.replacement _ h

end APFSib.LawsOfFormChapters2To5
