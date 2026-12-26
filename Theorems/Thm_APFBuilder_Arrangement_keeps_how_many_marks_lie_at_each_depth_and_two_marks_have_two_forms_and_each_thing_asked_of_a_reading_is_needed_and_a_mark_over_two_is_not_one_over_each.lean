/-
name: APFBuilder_Arrangement_keeps_how_many_marks_lie_at_each_depth_and_two_marks_have_two_forms_and_each_thing_asked_of_a_reading_is_needed_and_a_mark_over_two_is_not_one_over_each
title: Arrangement keeps how many marks lie at each depth and two marks have two forms and each thing asked of a reading is needed and a mark over two is not one over each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapters 1 and 2 of the book. Arrangement keeps the number of marks at each depth, which is less than which marks lie under which. Odd or even in marks tells the mark from the void and calling changes it. One name for every form is kept and does not tell.
 Proved here: rearranging_changes_no_depth, rearranging_keeps_how_many_marks_lie_at_each_depth, as_many_depths_as_marks, no_form_is_a_mark_over_itself, a_mark_beside_a_mark_is_no_arrangement_of_a_mark, a_mark_in_a_mark_is_no_arrangement_of_the_void, a_mark_in_a_mark_is_no_arrangement_of_a_mark_beside_a_mark, two_marks_exactly_when, odd_and_even_tells_and_is_not_kept, one_name_is_kept_and_does_not_tell, each_of_the_two_conditions_is_needed, they_read_alike_just_where_the_two_are_alike, a_mark_over_two_is_not_a_mark_over_each.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: arrangement keeps how many marks lie at each depth, and that does not say which mark lies under which. That crossing takes two marks away in general is in the older file on marks and is not proved again here. The numbers of forms of three, four and five marks are a program's and are not here. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_HowDeepTheMarksOfAFormLieAndOddOrEvenInMarks

set_option autoImplicit false

namespace APFBook.Marks

open LawsOfForm APFMark

theorem rearranging_changes_no_depth {a b : Form} (h : ArrangementEq a b) : deepest a = deepest b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | assoc a b c => simp [deepest, max_assoc]
  | comm a b => simp [deepest, max_comm]
  | unit a => simp [deepest]
  | cross _ ih => simp [deepest, ih]
  | left c _ ih => simp [deepest, ih]
  | right a _ ih => simp [deepest, ih]

theorem rearranging_keeps_how_many_marks_lie_at_each_depth {a b : Form} (h : ArrangementEq a b) : depths a = depths b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | assoc a b c => exact Multiset.add_assoc _ _ _
  | comm a b => exact Multiset.add_comm _ _
  | unit a => simp [depths]
  | cross _ ih => simp [depths, ih]
  | left c _ ih => simp [depths, ih]
  | right a _ ih => simp [depths, ih]

/-- the depths say how many marks there are -/
theorem as_many_depths_as_marks (a : Form) : (depths a).card = marksDrawn a := by
  induction a with
  | blank => rfl
  | cross a ih => simp [depths, marksDrawn, ih]
  | beside a b i j => simp [depths, marksDrawn, i, j]

/-- no form is a mark over itself -/
theorem no_form_is_a_mark_over_itself (a : Form) : a ≠ .cross a ∧ ¬ ArrangementEq a (.cross a) :=
  ⟨fun h => by have := congrArg marksDrawn h; simp [marksDrawn] at this,
    fun h => by have := rearranging_changes_no_count_of_marks h; simp [marksDrawn] at this⟩

theorem a_mark_beside_a_mark_is_no_arrangement_of_a_mark : ¬ ArrangementEq (Form.beside marked marked) marked :=
  fun h => absurd (rearranging_changes_no_count_of_marks h) (by decide)

theorem a_mark_in_a_mark_is_no_arrangement_of_the_void : ¬ ArrangementEq (Form.cross marked) Form.blank :=
  fun h => absurd (rearranging_changes_no_count_of_marks h) (by decide)

theorem a_mark_in_a_mark_is_no_arrangement_of_a_mark_beside_a_mark : ¬ ArrangementEq (Form.cross marked) (Form.beside marked marked) :=
  fun h => absurd (rearranging_changes_no_depth h) (by decide)

theorem two_marks_exactly_when (a : Form) :
    marksDrawn a = 2 ↔ ArrangementEq a (Form.cross marked) ∨ ArrangementEq a (Form.beside marked marked) := by
  constructor
  · induction a with
    | blank => intro h; simp [marksDrawn] at h
    | cross a _ =>
      intro h
      have h1 : marksDrawn a = 1 := by simpa [marksDrawn] using h
      exact .inl (.cross ((one_mark_exactly_when_it_rearranges_to_the_mark a).1 h1))
    | beside a b iha ihb =>
      intro h
      have h' : marksDrawn a + marksDrawn b = 2 := h
      have hc : (marksDrawn a = 0 ∧ marksDrawn b = 2) ∨ (marksDrawn a = 1 ∧ marksDrawn b = 1) ∨ (marksDrawn a = 2 ∧ marksDrawn b = 0) := by omega
      rcases hc with ⟨h0, h2⟩ | ⟨h1, h1'⟩ | ⟨h2, h0⟩
      · have e : ArrangementEq (.beside a b) b := .trans (.left b ((no_mark_exactly_when_it_rearranges_to_blank a).1 h0)) (.unit b)
        exact (ihb h2).imp (.trans e) (.trans e)
      · exact .inr (.trans (.left b ((one_mark_exactly_when_it_rearranges_to_the_mark a).1 h1)) (.right _ ((one_mark_exactly_when_it_rearranges_to_the_mark b).1 h1')))
      · have e : ArrangementEq (.beside a b) a := .trans (.comm a b) (.trans (.left a ((no_mark_exactly_when_it_rearranges_to_blank b).1 h0)) (.unit a))
        exact (iha h2).imp (.trans e) (.trans e)
  · rintro (h | h) <;> exact (rearranging_changes_no_count_of_marks h).trans (by decide)

/-- odd or even in marks tells the mark from the void. The law of crossing keeps it, the law of calling does not. It is neither the value nor its opposite -/
theorem odd_and_even_tells_and_is_not_kept :
    odd marked ≠ odd Form.blank ∧ odd (.cross marked) = odd Form.blank ∧ odd (.beside marked marked) ≠ odd marked ∧
      ¬ (∀ a b, Calculates a b → odd a = odd b) ∧ ¬ (∀ a, odd a = value a) ∧ ¬ (∀ a, odd a = !value a) :=
  ⟨by decide, by decide, by decide, fun h => absurd (h _ _ (.simplify .number)) (by decide),
    fun h => absurd (h (.beside marked marked)) (by decide), fun h => absurd (h marked) (by decide)⟩

/-- one name for every form is kept by every step, and is neither the value nor its opposite -/
theorem one_name_is_kept_and_does_not_tell (c : Bool) :
    (∀ a b : Form, Calculates a b → (fun _ : Form => c) a = (fun _ : Form => c) b) ∧ (fun _ : Form => c) marked = (fun _ : Form => c) Form.blank ∧
      ¬ (∀ a, c = value a) ∧ ¬ (∀ a, c = !value a) := by
  refine ⟨fun _ _ _ => rfl, rfl, fun h => ?_, fun h => ?_⟩
  · have := (h marked).symm.trans (h .blank); revert this; decide
  · have := (h marked).symm.trans (h .blank); revert this; decide

/-- so of the two things that the theorem on a reading asks, each is needed: that every step keeps it, and that it tells the mark from the void -/
theorem each_of_the_two_conditions_is_needed :
    (∃ v : Form → Bool, v marked ≠ v Form.blank ∧ ¬ (v = value ∨ v = fun f => !value f)) ∧
      ∃ v : Form → Bool, (∀ a b, Calculates a b → v a = v b) ∧ ¬ (v = value ∨ v = fun f => !value f) := by
  refine ⟨⟨odd, by decide, ?_⟩, ⟨fun _ => true, fun _ _ _ => rfl, ?_⟩⟩
  · rintro (h | h)
    · exact odd_and_even_tells_and_is_not_kept.2.2.2.2.1 fun a => congrFun h a
    · exact odd_and_even_tells_and_is_not_kept.2.2.2.2.2 fun a => congrFun h a
  · rintro (h | h)
    · exact (one_name_is_kept_and_does_not_tell true).2.2.1 fun a => congrFun h a
    · exact (one_name_is_kept_and_does_not_tell true).2.2.2 fun a => congrFun h a

/-- a mark over two forms and a mark over each read alike just where the two are alike -/
theorem they_read_alike_just_where_the_two_are_alike (ρ : Nat → Bool) :
    eval ρ (.cross (.beside (.var 0) (.var 1))) = eval ρ (.beside (.cross (.var 0)) (.cross (.var 1))) ↔ ρ 0 = ρ 1 := by
  simp only [eval]; cases ρ 0 <;> cases ρ 1 <;> decide

theorem a_mark_over_two_is_not_a_mark_over_each :
    ¬ Algebra (.cross (.beside (.var 0) (.var 1))) (.beside (.cross (.var 0)) (.cross (.var 1))) := fun h => by
  have := (they_read_alike_just_where_the_two_are_alike fun n => decide (n = 0)).1 (((APFCalculus.where_sides_are_left_open_forms_are_equal_exactly_when_they_read_alike _ _).1 h) _)
  revert this; decide

end APFBook.Marks
