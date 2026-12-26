/-
name: APFBuilder_HowDeepTheMarksOfAFormLieAndOddOrEvenInMarks
title: How deep the marks of a form lie and odd or even in marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: deepest, depths, odd. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFMark_MarksDrawnAndArrangementsWithAHole
import Theorems.Thm_APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks
import Theorems.Thm_APFCalculus_the_calculus_of_the_inputs_in_seven_lines_from_the_Laws_of_Form_definitions_alone_and_no_reading_it_keeps_counts_marks_or_tells_which_was_drawn_first
import Theorems.Thm_LawsOfForm_every_form_calculates_to_the_mark_or_the_void_so_its_value_is_forced_by_the_two_initials_up_to_which_side_is_called_marked_and_nor2_settle_and_eval_follow
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFBook.Marks

open LawsOfForm APFMark

/-- how deep the deepest mark lies -/
def deepest : Form → Nat
  | .blank => 0
  | .cross a => deepest a + 1
  | .beside a b => max (deepest a) (deepest b)

/-- for each mark of a form, how many marks it lies under -/
def depths : Form → Multiset Nat
  | .blank => 0
  | .cross a => 0 ::ₘ (depths a).map (· + 1)
  | .beside a b => depths a + depths b

/-- odd or even in marks -/
def odd (a : Form) : Bool := marksDrawn a % 2 == 1

end APFBook.Marks
