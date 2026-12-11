/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_Laws_of_Form_Chapter_12_the_four_experiments_and_the_close_what_marks_the_space_it_stands_in_is_confused_with_the_mark_and_can_be_put_for_it_anywhere_on_readings_named
title: Laws of Form, Chapter 12: the four experiments and the close. What marks the space it stands in is
 confused with the mark, and can be put for it anywhere. On readings named
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 10:19 Pacific: "do 12 then continue into the
 rest of the book - lets get it 100% into lean." A direction; not a ruling. The source: G. Spencer-Brown,
 Laws of Form, Julian Press 1972, Chapter 12, printed pages 69 to 76 of the author's copy (sha256
 1d1112350b9cf616a52bd406284f05a7fa8efe54dab6cbd37b21c005ba3928eb), read by this seat page by page. ON FILE
 AND FOUND BY THE LOOKS. The archive's full-book series (Prove2Me, LawsOfForm, BookSeries): its coverage
 page keeps the four experiments as context and says that the closing sentence on the observer, the mark
 and the first distinction is not typed as an identity; its eighth mission types the four observer places
 of the chapter's note, and is not in this tree. The builder's file on the value forced (in this tree):
 every form simplifies to the mark or the void as its value says, and forms that calculate to each other
 have one value. Imported: that file, and with it the archive's definitions of the arithmetic and the
 algebra, byte for byte.
status: PROVED, on three readings named here. (R1) A circle is a cross; a mark standing for a side of it is
 the mark standing on that side; the chapter's equality, read there as a confusing of two things, is the
 archive's Calculates, which by the files on record is having one value. (R2) A thing distinguishes the
 space it stands in when that space has the marked value whatever else stands in it. (R3) Two things can
 stand for each other when either can be put for the other at every place of any expression with no value
 changed. No definition is added: the readings
 are written out in the statements.
statement: in words.
 1. First experiment. A circle with its mark outside, the mark taken as a circle, is confused with one
    circle.
 2. Second experiment. A circle with its mark inside, the mark taken as a circle, is confused with nothing.
 3. Third experiment. A circle with a circle on both sides is confused with the two circles left when it is
    taken away, and with one circle; and that is the second experiment done first.
 4. A circle with one mark on both sides tells nothing apart; with nothing on both sides it does.
 5. Fourth experiment. A bare circle is confused with a circle and a mark outside it; a circumference
    round nothing has the mark's value, and is the mark.
 6. The close. What marks the space it stands in, whatever else stands there, is confused with the mark;
    and what is confused with the mark does so.
 7. A distinction drawn marks the space it stands in exactly when its inside is unmarked; and any cross
    tells its inside from itself.
 8. The first distinction is the mark, and marks every space it stands in.
 9. Forms confused with each other stay so under a cross and beside anything.
 10. A form that marks its space can be put for the mark at every place of any expression, and back, with
     no value changed.
note: What it shows. Statements 1 and 2 are the two laws of the arithmetic, as the chapter finds them in
 the form. Statement 6 is the chapter's sentence that an observer, who distinguishes the space he occupies,
 is also a mark, on reading R2. Statements 7 and 8 are its two sentences that a distinction drawn is a mark
 distinguishing its space and that a mark draws a distinction. Statements 8, 9 and 10 are its last
 sentence: the first distinction is the mark as the archive defines it; a thing that marks its space is
 confused with the mark and interchangeable with it. WHAT IS A READING AND NOT THE BOOK. R2 is this seat's
 form of what the chapter says of the observer and the space he is in. On it an observer is confused with
 the mark; it need not be the same arrangement, as two marks side by side show. The chapter's last word,
 that the three are the same in the form, is typed here as that, and no more. NOT SHOWN. The chapter's opening sentences, and its two kinds of reference of a side. That
 the occupant of the inputs is a form of this kind. Anything of a record, a hold, a step or a cost. That
 Chapter 12 is in the basement: it is not. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_LawsOfForm_every_form_calculates_to_the_mark_or_the_void_so_its_value_is_forced_by_the_two_initials_up_to_which_side_is_called_marked_and_nor2_settle_and_eval_follow

set_option autoImplicit false

namespace APFSib.LawsOfFormChapter12

open LawsOfForm
open LawsOfForm.TheValueForced

/-- **1. First experiment** (printed pages 70 and 71). A circle with its mark outside it, the mark taken as
a circle, is two circles side by side, and is confused with one. -/
theorem first_experiment_a_circle_with_its_mark_outside_taken_as_a_circle_is_confused_with_one_circle :
    Calculates (Form.beside marked marked) marked ∧
      value (Form.beside marked marked) = value marked :=
  ⟨Calculates.simplify Simplifies.number, rfl⟩

/-- **2. Second experiment** (pages 71 and 72). A circle with its mark inside it, the mark taken as a
circle, is a circle in a circle, and is confused with nothing. -/
theorem second_experiment_a_circle_with_its_mark_inside_taken_as_a_circle_is_confused_with_nothing :
    Calculates (Form.cross marked) Form.blank ∧ value (Form.cross marked) = value Form.blank :=
  ⟨Calculates.simplify Simplifies.order, rfl⟩

/-- **3. Third experiment** (pages 72 to 74). A circle with a circle on both sides is confused with the two
circles left when it is taken away, and so with one circle; and it is confused with nothing beside a
circle, which is the second experiment done first. -/
theorem third_experiment_a_circle_with_a_circle_on_both_sides_can_be_taken_away_and_one_circle_is_left :
    Calculates (Form.beside (Form.cross marked) marked) (Form.beside marked marked) ∧
      Calculates (Form.beside (Form.cross marked) marked) marked ∧
      Calculates (Form.beside (Form.cross marked) marked) (Form.beside Form.blank marked) := by
  have s1 : Simplifies (Form.beside (Form.cross marked) marked) (Form.beside Form.blank marked) :=
    Simplifies.left marked Simplifies.order
  have s2 : Simplifies (Form.beside Form.blank marked) marked :=
    Simplifies.arrangement (ArrangementEq.unit marked)
  have c : Calculates (Form.beside (Form.cross marked) marked) marked :=
    Calculates.simplify (Simplifies.trans s1 s2)
  exact ⟨Calculates.trans c (Calculates.symm (Calculates.simplify Simplifies.number)), c,
    Calculates.simplify s1⟩

/-- **4. What the third experiment turns on.** A circle with one mark on both sides tells nothing apart:
the space has the same value with the circle taken away. With nothing on both sides it does tell: taking it
away changes the value. -/
theorem a_circle_with_one_mark_on_both_sides_tells_nothing_apart_and_with_nothing_on_both_sides_it_does
    (m : Form) (hm : value m = true) :
    value (Form.beside (Form.cross m) m) = value (Form.beside m m) ∧
      value (Form.beside (Form.cross Form.blank) Form.blank) ≠
        value (Form.beside Form.blank Form.blank) := by
  refine ⟨?_, by decide⟩
  simp [value, hm]

/-- **5. Fourth experiment** (pages 75 and 76). A bare circle is confused with a circle and a mark outside
it. A circumference round nothing has the mark's value, and is the mark as the archive defines it. -/
theorem fourth_experiment_a_bare_circle_is_confused_with_a_circle_and_a_mark_outside_it_and_a_circumference_round_nothing_is_the_mark :
    Calculates marked (Form.beside marked marked) ∧ value (Form.cross Form.blank) = true ∧
      Form.cross Form.blank = marked :=
  ⟨Calculates.symm (Calculates.simplify Simplifies.number), rfl, rfl⟩

/-- **6. The close: what distinguishes the space it occupies is a mark** (page 76), on reading R2. A form
marks the space it stands in, whatever else stands there, exactly when it is confused with the mark. -/
theorem what_marks_the_space_it_stands_in_whatever_else_stands_there_is_confused_with_the_mark_and_conversely
    (o : Form) : (∀ y : Form, value (Form.beside o y) = true) ↔ Calculates o marked := by
  constructor
  · intro h
    have ho : value o = true := by
      have h0 := h Form.blank
      simpa [value] using h0
    have s := every_form_simplifies_to_the_mark_or_the_void_as_its_value_says o
    rw [ho] at s
    exact Calculates.simplify s
  · intro h y
    have hv : value o = true := two_forms_that_calculate_to_each_other_have_one_value h
    simp [value, hv]

/-- **7. A distinction drawn is a mark distinguishing its space, and a mark draws a distinction** (page
76). A cross marks the space it stands in, whatever else stands there, exactly when its inside is unmarked;
and any cross tells its inside from itself. -/
theorem a_distinction_drawn_marks_the_space_it_stands_in_exactly_when_its_inside_is_unmarked_and_any_cross_tells_its_inside_from_itself
    (x : Form) :
    ((∀ y : Form, value (Form.beside (Form.cross x) y) = true) ↔ value x = false) ∧
      value (Form.cross x) ≠ value x := by
  refine ⟨⟨fun h => ?_, fun h y => ?_⟩, ?_⟩
  · have h0 := h Form.blank
    simpa [value] using h0
  · simp [value, h]
  · cases hx : value x <;> simp [value, hx]

/-- **8. The first distinction is the mark, and marks every space it stands in.** -/
theorem the_first_distinction_is_the_mark_and_marks_every_space_it_stands_in (y : Form) :
    Form.cross Form.blank = marked ∧ value (Form.beside marked y) = true :=
  ⟨rfl, by simp [value, marked]⟩

/-- **9. Forms confused with each other stay so under a cross and beside anything.** -/
theorem forms_confused_with_each_other_stay_so_under_a_cross_and_beside_anything {a b : Form}
    (h : Calculates a b) (c : Form) :
    Calculates (Form.cross a) (Form.cross b) ∧ Calculates (Form.beside a c) (Form.beside b c) ∧
      Calculates (Form.beside c a) (Form.beside c b) := by
  induction h with
  | simplify s =>
    exact ⟨Calculates.simplify (Simplifies.cross s), Calculates.simplify (Simplifies.left c s),
      Calculates.simplify (Simplifies.right c s)⟩
  | symm _ ih => exact ⟨Calculates.symm ih.1, Calculates.symm ih.2.1, Calculates.symm ih.2.2⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨Calculates.trans ih1.1 ih2.1, Calculates.trans ih1.2.1 ih2.2.1,
      Calculates.trans ih1.2.2 ih2.2.2⟩

/-- **10. Interchangeable** (page 76), on reading R3. A form that marks its space can be put for the mark
at every place of any expression, and back, with no value changed. -/
theorem a_form_that_marks_its_space_can_be_put_for_the_mark_at_every_place_of_any_expression_and_back
    (o : Form) (ho : ∀ y : Form, value (Form.beside o y) = true) (x : Nat) (e : Expr)
    (ρ : Nat → Bool) :
    eval ρ (replaceVar x (embed o) e) = eval ρ (replaceVar x (embed marked) e) := by
  have hv : value o = value marked := by
    have h0 := ho Form.blank
    simpa [value, marked] using h0
  have key : ∀ e : Expr,
      eval ρ (LawsOfForm.subst (fun y => if y = x then embed o else Expr.var y) e) =
        eval ρ (LawsOfForm.subst (fun y => if y = x then embed marked else Expr.var y) e) := by
    intro e
    induction e with
    | blank => rfl
    | var y =>
      by_cases hy : y = x
      · simp [LawsOfForm.subst, hy, an_expression_with_no_variable_reads_its_forms_value, hv]
      · simp [LawsOfForm.subst, hy]
    | cross a ih => simp [LawsOfForm.subst, eval, ih]
    | beside a b iha ihb => simp [LawsOfForm.subst, eval, iha, ihb]
  exact key e

end APFSib.LawsOfFormChapter12
