/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks
title: On Spencer-Brown's arrangements counted by the marks drawn: a step with no mark changes no value; the least marks for a value are those of the simple expression, reached exactly by its rearrangements; erasing takes two marks; and the wave is one mark drawn at each step
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:54 Pacific time ("Yes, let’s take that up and then plan
 to return to this with its lessons in hand"). The note of session EthanBrooke-01WrrBvt of 2026-11-25
 (NOTE_the_inputs_from_the_mark_first_pass...), whose statements A1, A2 and B, proved there by hand, are
 typed here, with its finding on erasing. Def_APFMark_MarksDrawnAndArrangementsWithAHole.
 Def_LawsOfForm_Arithmetic and Def_LawsOfForm_Reentry, the archive's files. FOUNDATION_INPUTS is not
 consumed: no declared form is used.
consumes_inputs: none.
named_hypotheses: none. These are theorems of the arithmetic of marks with a count.
statement: Part A. (an_arrangement_with_no_mark_is_unmarked) (a_marked_arrangement_has_a_mark)
 (the_marks_of_a_filled_hole) (what_a_hole_makes_of_an_arrangement_goes_by_its_value)
 (a_hole_with_no_mark_changes_no_value) (a_hole_that_changes_a_value_has_a_mark)
 (a_hole_that_sends_both_values_to_marked_has_a_mark)
 (a_hole_that_sends_both_values_to_unmarked_has_two_marks) (the_hole_that_erases_has_two_marks)
 (what_the_erasing_hole_makes_of_a_simple_expression_simplifies_to_blank).
 Part B. (rearranging_changes_no_count_of_marks) (rearranging_changes_no_value)
 (simplifying_changes_no_value) (simplifying_never_adds_a_mark)
 (the_law_of_calling_takes_one_mark_away_and_the_law_of_crossing_two)
 (no_mark_exactly_when_it_rearranges_to_blank) (one_mark_exactly_when_it_rearranges_to_the_mark)
 (the_least_marks_for_each_value) the marks of the simple expression of an arrangement's value are no
 more than the marks drawn in it, with equality exactly when it rearranges to that simple expression.
 Part C. (each_crossing_draws_one_mark) (crossing_again_and_again_reads_the_wave)
 (blank_crossed_an_even_number_of_times_simplifies_to_blank)
 (blank_crossed_an_odd_number_of_times_simplifies_to_the_mark).
 Part D. (what_brings_a_side_back_after_it_is_turned_over_has_a_mark) where one arrangement with a hole
 turns the value of an arrangement over and a second brings it back, each has a mark.
reading: under the reading that the records a process keeps are the marks drawn in it, a process that
 keeps no record changes no value, any change of a value takes a mark, and erasing takes two. The wave
 as crossings is one mark drawn at each step, and what it comes to after an even number is blank.
not_claimed: that a process of the inputs is an arrangement with a hole; that any input is derived from
 the mark; that the count of marks is the bill of the inputs; anything about a family of distinctions,
 capacity, a joint record or "enforceable"; that the marks which cancel under the law of crossing are or
 are not paid for (the inputs' sentence on that is the author's to read); time as a primitive.
-/
import Definitions.Def_APFMark_MarksDrawnAndArrangementsWithAHole
import Definitions.Def_LawsOfForm_Reentry
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark
open LawsOfForm

/-! ## Part A. A step with no mark changes no value -/

theorem an_arrangement_with_no_mark_is_unmarked (a : Form) (h : marksDrawn a = 0) :
    value a = false := by
  induction a with
  | blank => rfl
  | cross a _ => exact absurd h (Nat.succ_ne_zero _)
  | beside a b iha ihb =>
    have h' : marksDrawn a + marksDrawn b = 0 := h
    have ha : marksDrawn a = 0 := by omega
    have hb : marksDrawn b = 0 := by omega
    show (value a || value b) = false
    rw [iha ha, ihb hb]
    rfl

theorem a_marked_arrangement_has_a_mark (a : Form) (h : value a = true) : 1 ≤ marksDrawn a := by
  by_contra hc
  have h0 : marksDrawn a = 0 := by omega
  rw [an_arrangement_with_no_mark_is_unmarked a h0] at h
  exact Bool.noConfusion h

theorem the_marks_of_a_filled_hole (c : Hole) (a : Form) :
    marksDrawn (fill c a) = holeMarks c + marksDrawn a := by
  induction c with
  | here =>
    show marksDrawn a = 0 + marksDrawn a
    omega
  | under c ih =>
    show marksDrawn (fill c a) + 1 = holeMarks c + 1 + marksDrawn a
    omega
  | before c b ih =>
    show marksDrawn (fill c a) + marksDrawn b = holeMarks c + marksDrawn b + marksDrawn a
    omega
  | after b c ih =>
    show marksDrawn b + marksDrawn (fill c a) = marksDrawn b + holeMarks c + marksDrawn a
    omega

theorem what_a_hole_makes_of_an_arrangement_goes_by_its_value (c : Hole) (a b : Form)
    (h : value a = value b) : value (fill c a) = value (fill c b) := by
  induction c with
  | here => exact h
  | under c ih =>
    show (!(value (fill c a))) = !(value (fill c b))
    rw [ih]
  | before c d ih =>
    show (value (fill c a) || value d) = (value (fill c b) || value d)
    rw [ih]
  | after d c ih =>
    show (value d || value (fill c a)) = (value d || value (fill c b))
    rw [ih]

theorem a_hole_with_no_mark_changes_no_value (c : Hole) (h : holeMarks c = 0) (a : Form) :
    value (fill c a) = value a := by
  induction c with
  | here => rfl
  | under c _ => exact absurd h (Nat.succ_ne_zero _)
  | before c b ih =>
    have h' : holeMarks c + marksDrawn b = 0 := h
    have hc : holeMarks c = 0 := by omega
    have hb : marksDrawn b = 0 := by omega
    show (value (fill c a) || value b) = value a
    rw [ih hc, an_arrangement_with_no_mark_is_unmarked b hb, Bool.or_false]
  | after b c ih =>
    have h' : marksDrawn b + holeMarks c = 0 := h
    have hc : holeMarks c = 0 := by omega
    have hb : marksDrawn b = 0 := by omega
    show (value b || value (fill c a)) = value a
    rw [ih hc, an_arrangement_with_no_mark_is_unmarked b hb, Bool.false_or]

theorem a_hole_that_changes_a_value_has_a_mark (c : Hole) (a : Form)
    (h : value (fill c a) ≠ value a) : 1 ≤ holeMarks c := by
  by_contra hc
  exact h (a_hole_with_no_mark_changes_no_value c (by omega) a)

theorem a_hole_that_sends_both_values_to_marked_has_a_mark (c : Hole)
    (h : ∀ a, value (fill c a) = true) : 1 ≤ holeMarks c := by
  apply a_hole_that_changes_a_value_has_a_mark c Form.blank
  rw [h Form.blank]
  intro h1
  have h2 : (true : Bool) = false := h1
  exact Bool.noConfusion h2

theorem a_hole_that_sends_both_values_to_unmarked_has_two_marks (c : Hole)
    (h : ∀ a, value (fill c a) = false) : 2 ≤ holeMarks c := by
  induction c with
  | here =>
    have h1 : value marked = false := h marked
    have h2 : (true : Bool) = false := h1
    exact Bool.noConfusion h2
  | under c _ =>
    have hq : ∀ a, value (fill c a) = true := by
      intro a
      have h1 : (!(value (fill c a))) = false := h a
      cases hv : value (fill c a)
      · simp [hv] at h1
      · rfl
    have h3 := a_hole_that_sends_both_values_to_marked_has_a_mark c hq
    show 2 ≤ holeMarks c + 1
    omega
  | before c b ih =>
    have hq : ∀ a, value (fill c a) = false := by
      intro a
      have h1 : (value (fill c a) || value b) = false := h a
      cases hv : value (fill c a)
      · rfl
      · simp [hv] at h1
    have h3 := ih hq
    show 2 ≤ holeMarks c + marksDrawn b
    omega
  | after b c ih =>
    have hq : ∀ a, value (fill c a) = false := by
      intro a
      have h1 : (value b || value (fill c a)) = false := h a
      cases hv : value (fill c a)
      · rfl
      · simp [hv] at h1
    have h3 := ih hq
    show 2 ≤ marksDrawn b + holeMarks c
    omega

theorem the_hole_that_erases_has_two_marks :
    (∀ a, value (fill (Hole.under (Hole.before Hole.here marked)) a) = false) ∧
      holeMarks (Hole.under (Hole.before Hole.here marked)) = 2 := by
  refine ⟨fun a => ?_, rfl⟩
  show (!(value a || value marked)) = false
  have e : value marked = true := rfl
  rw [e, Bool.or_true]
  rfl

theorem what_the_erasing_hole_makes_of_a_simple_expression_simplifies_to_blank (v : Bool) :
    Simplifies (fill (Hole.under (Hole.before Hole.here marked)) (normal v)) Form.blank := by
  cases v
  · show Simplifies (Form.cross (Form.beside Form.blank marked)) Form.blank
    exact Simplifies.trans
      (Simplifies.cross (Simplifies.arrangement (ArrangementEq.unit marked))) Simplifies.order
  · show Simplifies (Form.cross (Form.beside marked marked)) Form.blank
    exact Simplifies.trans (Simplifies.cross Simplifies.number) Simplifies.order

/-! ## Part B. The least marks for a value -/

theorem rearranging_changes_no_count_of_marks {a b : Form} (h : ArrangementEq a b) :
    marksDrawn a = marksDrawn b := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | assoc a b c =>
    show marksDrawn a + marksDrawn b + marksDrawn c = marksDrawn a + (marksDrawn b + marksDrawn c)
    omega
  | comm a b =>
    show marksDrawn a + marksDrawn b = marksDrawn b + marksDrawn a
    omega
  | unit a =>
    show 0 + marksDrawn a = marksDrawn a
    omega
  | cross _ ih =>
    simp only [marksDrawn]
    omega
  | left c _ ih =>
    simp only [marksDrawn]
    omega
  | right a _ ih =>
    simp only [marksDrawn]
    omega

theorem rearranging_changes_no_value {a b : Form} (h : ArrangementEq a b) : value a = value b := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | assoc a b c =>
    show ((value a || value b) || value c) = (value a || (value b || value c))
    exact Bool.or_assoc _ _ _
  | comm a b =>
    show (value a || value b) = (value b || value a)
    exact Bool.or_comm _ _
  | unit a =>
    show (false || value a) = value a
    exact Bool.false_or _
  | cross _ ih =>
    simp only [value, ih]
  | left c _ ih =>
    simp only [value, ih]
  | right a _ ih =>
    simp only [value, ih]

theorem simplifying_changes_no_value {a b : Form} (h : Simplifies a b) : value a = value b := by
  induction h with
  | refl a => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | arrangement h => exact rearranging_changes_no_value h
  | number => rfl
  | order => rfl
  | cross _ ih =>
    simp only [value, ih]
  | left c _ ih =>
    simp only [value, ih]
  | right a _ ih =>
    simp only [value, ih]

theorem simplifying_never_adds_a_mark {a b : Form} (h : Simplifies a b) :
    marksDrawn b ≤ marksDrawn a := by
  induction h with
  | refl a => exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih2 ih1
  | arrangement h => exact Nat.le_of_eq (rearranging_changes_no_count_of_marks h).symm
  | number => decide
  | order => decide
  | cross _ ih =>
    simp only [marksDrawn]
    omega
  | left c _ ih =>
    simp only [marksDrawn]
    omega
  | right a _ ih =>
    simp only [marksDrawn]
    omega

theorem the_law_of_calling_takes_one_mark_away_and_the_law_of_crossing_two :
    marksDrawn (Form.beside marked marked) = marksDrawn marked + 1 ∧
      marksDrawn (Form.cross marked) = marksDrawn Form.blank + 2 :=
  ⟨rfl, rfl⟩

theorem no_mark_exactly_when_it_rearranges_to_blank (a : Form) :
    marksDrawn a = 0 ↔ ArrangementEq a Form.blank := by
  constructor
  · intro h
    induction a with
    | blank => exact ArrangementEq.refl _
    | cross a _ => exact absurd h (Nat.succ_ne_zero _)
    | beside a b iha ihb =>
      have h' : marksDrawn a + marksDrawn b = 0 := h
      have ha := iha (by omega)
      have hb := ihb (by omega)
      exact ArrangementEq.trans (ArrangementEq.left b ha)
        (ArrangementEq.trans (ArrangementEq.unit b) hb)
  · intro h
    exact rearranging_changes_no_count_of_marks h

theorem one_mark_exactly_when_it_rearranges_to_the_mark (a : Form) :
    marksDrawn a = 1 ↔ ArrangementEq a marked := by
  constructor
  · intro h
    induction a with
    | blank => exact absurd h (by decide)
    | cross a _ =>
      have h' : marksDrawn a + 1 = 1 := h
      exact ArrangementEq.cross
        ((no_mark_exactly_when_it_rearranges_to_blank a).mp (by omega))
    | beside a b iha ihb =>
      have h' : marksDrawn a + marksDrawn b = 1 := h
      by_cases hb : marksDrawn b = 0
      · have ha := iha (by omega)
        have hb' := (no_mark_exactly_when_it_rearranges_to_blank b).mp hb
        exact ArrangementEq.trans (ArrangementEq.right a hb')
          (ArrangementEq.trans (ArrangementEq.comm a Form.blank)
            (ArrangementEq.trans (ArrangementEq.unit a) ha))
      · have hb1 := ihb (by omega)
        have ha' := (no_mark_exactly_when_it_rearranges_to_blank a).mp (by omega)
        exact ArrangementEq.trans (ArrangementEq.left b ha')
          (ArrangementEq.trans (ArrangementEq.unit b) hb1)
  · intro h
    exact rearranging_changes_no_count_of_marks h

theorem the_least_marks_for_each_value (a : Form) :
    marksDrawn (normal (value a)) ≤ marksDrawn a ∧
      (marksDrawn a = marksDrawn (normal (value a)) ↔ ArrangementEq a (normal (value a))) := by
  cases hv : value a
  · exact ⟨Nat.zero_le _, no_mark_exactly_when_it_rearranges_to_blank a⟩
  · exact ⟨a_marked_arrangement_has_a_mark a hv, one_mark_exactly_when_it_rearranges_to_the_mark a⟩

/-! ## Part C. The wave drawn in marks -/

theorem each_crossing_draws_one_mark (a : Form) (t : Nat) :
    marksDrawn (Form.cross^[t] a) = marksDrawn a + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    show marksDrawn (Form.cross^[t] a) + 1 = marksDrawn a + (t + 1)
    omega

theorem crossing_again_and_again_reads_the_wave (a : Form) (t : Nat) :
    value (Form.cross^[t] a) = oscillator (value a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    show (!(value (Form.cross^[t] a))) = !(oscillator (value a) t)
    rw [ih]

theorem blank_crossed_an_even_number_of_times_simplifies_to_blank (k : Nat) :
    Simplifies (Form.cross^[2 * k] Form.blank) Form.blank := by
  induction k with
  | zero => exact Simplifies.refl _
  | succ k ih =>
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Simplifies.trans (Simplifies.cross (Simplifies.cross ih)) Simplifies.order

theorem blank_crossed_an_odd_number_of_times_simplifies_to_the_mark (k : Nat) :
    Simplifies (Form.cross^[2 * k + 1] Form.blank) marked := by
  rw [Function.iterate_succ_apply']
  exact Simplifies.cross (blank_crossed_an_even_number_of_times_simplifies_to_blank k)

/-! ## Part D. Bringing a side back takes a mark -/

theorem what_brings_a_side_back_after_it_is_turned_over_has_a_mark (t k : Hole) (a : Form)
    (hover : value (fill t a) ≠ value a) (hback : value (fill k (fill t a)) = value a) :
    1 ≤ holeMarks t ∧ 1 ≤ holeMarks k := by
  refine ⟨a_hole_that_changes_a_value_has_a_mark t a hover,
    a_hole_that_changes_a_value_has_a_mark k (fill t a) ?_⟩
  rw [hback]
  exact fun h => hover h.symm

end APFMark
