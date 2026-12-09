/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: LawsOfForm_every_form_calculates_to_the_mark_or_the_void_so_its_value_is_forced_by_the_two_initials_up_to_which_side_is_called_marked_and_nor2_settle_and_eval_follow
title: Every form calculates to the mark or the void; so its value is forced by the two initials, up to which side
 is called marked; and nor2, settle and eval follow
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 11:44 Pacific: "That's fantastic progress let's
 continue", to this seat's next target: the marks world, 25 of the 47 definitional choices of BASIS version 6. The
 tree's typing of Spencer-Brown's primary arithmetic (Def_LawsOfForm_Arithmetic: forms, the mark, the two
 initials number and order as `Simplifies`, calculation as `Calculates`), his algebra (Def_LawsOfForm_Algebra)
 and his modulator (Def_LawsOfForm_Modulator), used as they stand. No ruling is used.
status: PROVED, of the tree's typing of Laws of Form, with no hypothesis but the data of each statement.
statement: in words.
 1. Two arrangements of one form have one value; a form and what it simplifies to have one value; two forms
    that calculate to each other have one value.
 2. Every form simplifies to the mark or the void, the one its value names: the arithmetic is complete.
 3. So a reading of forms that calculation keeps and that reads the mark as marked and the void as not is the
    value; and a reading that calculation keeps and that tells the mark from the void is the value or its
    opposite. The value is forced by the two initials, up to which side is called marked.
 4. The modulator's nor2 is the value of a cross over two contents, the mark or the void as each input says.
 5. settle is the step done again and again.
 6. An expression with no variable reads its form's value. Filling each variable with the mark or the void it
    stands for gives a form whose value is the evaluation. So a reading of expressions that reads forms by their
    value and reads a variable as what it stands for is eval.
note: What it shows. Of the 47 definitional choices of BASIS version 6, four are not choices: `value` (forced by
 number and order, and that the mark is told from the void, up to which side is called marked), `nor2` (the value
 of a cross over two), `settle` (iteration) and `eval` (the value, with a variable read as what it stands for).
 What stays is the source as typed: forms, the mark, expressions, and the wiring of the modulator, `eightStep`.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Arithmetic
import Definitions.Def_LawsOfForm_Algebra
import Definitions.Def_LawsOfForm_Modulator

set_option autoImplicit false

namespace LawsOfForm.TheValueForced

open LawsOfForm

theorem two_arrangements_of_one_form_have_one_value {a b : Form} (h : ArrangementEq a b) : value a = value b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | assoc a b c => simp [value, Bool.or_assoc]
  | comm a b => simp [value, Bool.or_comm]
  | unit a => simp [value]
  | cross _ ih => simp [value, ih]
  | left c _ ih => simp [value, ih]
  | right a _ ih => simp [value, ih]

theorem a_form_and_what_it_simplifies_to_have_one_value {a b : Form} (h : Simplifies a b) : value a = value b := by
  induction h with
  | refl => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | arrangement h => exact two_arrangements_of_one_form_have_one_value h
  | number => simp [value, marked]
  | order => simp [value, marked]
  | cross _ ih => simp [value, ih]
  | left c _ ih => simp [value, ih]
  | right a _ ih => simp [value, ih]

theorem two_forms_that_calculate_to_each_other_have_one_value {a b : Form} (h : Calculates a b) : value a = value b := by
  induction h with
  | simplify h => exact a_form_and_what_it_simplifies_to_have_one_value h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem every_form_simplifies_to_the_mark_or_the_void_as_its_value_says (f : Form) : Simplifies f (normal (value f)) := by
  induction f with
  | blank => exact Simplifies.refl _
  | cross a ih =>
    have h1 : Simplifies (Form.cross a) (Form.cross (normal (value a))) := Simplifies.cross ih
    cases hv : value a with
    | false =>
      rw [hv] at h1
      simpa [value, hv, normal, marked] using h1
    | true =>
      rw [hv] at h1
      refine Simplifies.trans h1 ?_
      simpa [value, hv, normal, marked] using Simplifies.order
  | beside a b iha ihb =>
    have h1 : Simplifies (Form.beside a b) (Form.beside (normal (value a)) (normal (value b))) :=
      Simplifies.trans (Simplifies.left b iha) (Simplifies.right _ ihb)
    refine Simplifies.trans h1 ?_
    show Simplifies (Form.beside (normal (value a)) (normal (value b))) (normal (value a || value b))
    generalize value a = va
    generalize value b = vb
    cases va <;> cases vb
    · exact Simplifies.arrangement (ArrangementEq.unit _)
    · exact Simplifies.arrangement (ArrangementEq.unit _)
    · exact Simplifies.arrangement (ArrangementEq.trans (ArrangementEq.comm _ _) (ArrangementEq.unit _))
    · exact Simplifies.number


theorem a_reading_of_forms_kept_by_calculation_that_reads_the_mark_as_marked_and_the_void_as_not_is_the_value (v : Form → Bool) (hv : ∀ a b, Calculates a b → v a = v b)
    (hm : v marked = true) (hb : v Form.blank = false) : v = value := by
  funext f
  rw [hv f _ (Calculates.simplify (every_form_simplifies_to_the_mark_or_the_void_as_its_value_says f))]
  cases value f
  · exact hb
  · exact hm

theorem a_reading_kept_by_calculation_that_tells_the_mark_from_the_void_is_the_value_or_its_opposite (v : Form → Bool) (hv : ∀ a b, Calculates a b → v a = v b)
    (hd : v marked ≠ v Form.blank) : v = value ∨ v = fun f => !value f := by
  cases hm : v marked <;> cases hb : v Form.blank
  · exact absurd (hm.trans hb.symm) hd
  · right; funext f; rw [hv f _ (Calculates.simplify (every_form_simplifies_to_the_mark_or_the_void_as_its_value_says f))]; cases value f <;> simp [normal, hm, hb]
  · left; funext f; rw [hv f _ (Calculates.simplify (every_form_simplifies_to_the_mark_or_the_void_as_its_value_says f))]; cases value f <;> simp [normal, hm, hb]
  · exact absurd (hm.trans hb.symm) hd

theorem nor2_is_the_value_of_a_cross_over_two_contents (a b : Bool) : nor2 a b = value (Form.cross (Form.beside (normal a) (normal b))) := by
  cases a <;> cases b <;> rfl

theorem settle_is_the_step_done_again_and_again {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool) (a : Bool) (k : Nat)
    (s : Fin n → Bool) : settle step a k s = (step a)^[k] s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem an_expression_with_no_variable_reads_its_forms_value (ρ : Nat → Bool) (f : Form) : eval ρ (embed f) = value f := by
  induction f with
  | blank => rfl
  | cross a ih => simp [embed, eval, value, ih]
  | beside a b iha ihb => simp [embed, eval, value, iha, ihb]

theorem the_mark_reads_marked_and_the_void_reads_unmarked (b : Bool) : value (normal b) = b := by cases b <;> rfl

theorem filling_each_variable_with_the_mark_or_the_void_it_stands_for_gives_a_form_whose_value_is_the_evaluation (ρ : Nat → Bool) (e : Expr) :
    ∃ f : Form, subst (fun x => embed (normal (ρ x))) e = embed f ∧ value f = eval ρ e := by
  induction e with
  | blank => exact ⟨Form.blank, rfl, rfl⟩
  | var x => exact ⟨normal (ρ x), rfl, the_mark_reads_marked_and_the_void_reads_unmarked _⟩
  | cross a ih =>
    obtain ⟨f, hf, hv⟩ := ih
    exact ⟨Form.cross f, by simp [subst, hf, embed], by simp [value, eval, hv]⟩
  | beside a b iha ihb =>
    obtain ⟨f, hf, hv⟩ := iha
    obtain ⟨g, hg, hw⟩ := ihb
    exact ⟨Form.beside f g, by simp [subst, hf, hg, embed], by simp [value, eval, hv, hw]⟩

theorem a_reading_of_expressions_that_reads_forms_by_their_value_and_a_variable_as_what_it_stands_for_is_eval (w : (Nat → Bool) → Expr → Bool)
    (hform : ∀ ρ f, w ρ (embed f) = value f)
    (hfill : ∀ ρ e, w ρ e = w ρ (subst (fun x => embed (normal (ρ x))) e)) : w = eval := by
  funext ρ e
  obtain ⟨f, hf, hv⟩ := filling_each_variable_with_the_mark_or_the_void_it_stands_for_gives_a_form_whose_value_is_the_evaluation ρ e
  rw [hfill, hf, hform, hv]

end LawsOfForm.TheValueForced
