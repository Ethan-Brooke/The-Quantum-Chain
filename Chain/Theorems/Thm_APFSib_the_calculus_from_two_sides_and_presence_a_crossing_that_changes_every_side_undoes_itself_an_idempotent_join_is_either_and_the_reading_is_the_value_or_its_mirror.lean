/-
APF Foundation Ledger — theorem node (Sib, counting pass 17, 2026-12-11; not gated, not reviewed)
name: APFSib_the_calculus_from_two_sides_and_presence_a_crossing_that_changes_every_side_undoes_itself_an_idempotent_join_is_either_and_the_reading_is_the_value_or_its_mirror
title: The calculus from two sides and presence: a crossing that changes every side undoes itself, an idempotent join is "either", and the reading is the value or its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:40 ("can we derive the calculus yet?"). Built on the master's Laws of Form
 arithmetic (Def_LawsOfForm_Arithmetic) and row 713's completeness of calculation (two forms calculate to each other
 exactly when they have one value).
status: PROVED (standard axioms).
statement: (1) On two sides, a crossing that changes every side is the swap, and it undoes itself. (2) A join with
 the empty space as unit, order-free and idempotent, is "either" when the empty space reads unmarked and "both" when
 it reads marked. (3) Control: parity is a join with the empty space as unit, order-free, and reads two marks side by
 side as none. (4) So a reading of forms in which crossing changes the side and side by side is such a join is the
 calculus's value or its mirror. (5) Under such a reading two forms calculate to each other exactly when they read
 alike.
note: What it does to the calculus. Laws of Form's two initials are not content beyond two readings. Crossing:
 S1, a distinction's two sides are two places, and crossing goes to the other side (item 1 gives the law of crossing).
 Calling: presence, a space shows a side when some part of it shows it, so a form beside itself shows what it shows
 (idempotence), and with the empty space as unit this forces dominance (item 2); row 713's reading R4 is this
 presence reading. Which side is called marked is a label (item 4, the mirror), as which quarter turn is called i
 is. Item 5 then carries every calculation, by completeness. Not shown: that S1 and presence are themselves
 theorems; they are offered as what a distinction and a space are. Parity (item 3) shows presence is needed. The
 arrangement conventions (order-free, empty unit) are the calculus's own and are used as such.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_Laws_of_Form_Chapters_2_to_5_the_canons_that_are_mathematics_theorems_5_to_7_each_stated_theorem_8_in_its_stronger_form_and_the_two_rules_of_the_algebra_on_readings_named

set_option autoImplicit false

namespace APFSib.CalculusFromTwoSides

open LawsOfForm

/-- **1. On two sides, a crossing that changes every side is the swap, and it undoes itself:** the law of crossing
comes from the two sides. -/
theorem on_two_sides_the_crossing_that_changes_every_side_is_the_swap_and_undoes_itself (c : Bool → Bool)
    (hc : ∀ b, c b ≠ b) : c = (fun b => !b) ∧ ∀ b, c (c b) = b := by
  have h : ∀ b, c b = !b := by
    intro b; have := hc b; revert this; cases b <;> cases c _ <;> simp_all
  exact ⟨funext h, fun b => by rw [h, h, Bool.not_not]⟩

/-- **2. Side by side, a joining that leaves a form beside the empty space as it is, does not care for order, and
gives a form beside itself as itself (presence: a space shows a side if some part shows it) is one of the two
joins: "either" when the empty space reads unmarked, "both" when it reads marked.** The law of calling with the
empty space as unit forces dominance. -/
theorem a_join_with_the_empty_space_as_unit_order_free_and_idempotent_is_either_or_both (j : Bool → Bool → Bool)
    (u : Bool) (hunit : ∀ a, j u a = a) (hcomm : ∀ a b, j a b = j b a) (hidem : ∀ a, j a a = a) :
    (u = false → j = fun a b => a || b) ∧ (u = true → j = fun a b => a && b) := by
  constructor
  · rintro rfl
    funext a b
    cases a <;> cases b
    · exact hunit false
    · exact hunit true
    · rw [hcomm]; exact hunit true
    · exact hidem true
  · rintro rfl
    funext a b
    cases a <;> cases b
    · exact hidem false
    · rw [hcomm]; exact hunit false
    · exact hunit false
    · exact hunit true

/-- **3. Control: without calling (a form beside itself as itself), counting parts by parity also has the empty
space as unit and does not care for order, and under it two marks side by side read as none.** -/
theorem without_calling_parity_is_a_join_and_two_marks_read_as_none :
    (∀ a, xor false a = a) ∧ (∀ a b : Bool, xor a b = xor b a) ∧ xor true true = false := by decide

/-- **4. So a reading of forms in which crossing changes the side, a form beside the empty space reads as itself,
and side by side is order-free and idempotent, is the calculus's value or its mirror (which side is called
marked).** -/
theorem a_reading_by_two_sides_and_presence_is_the_value_or_its_mirror (v : Form → Bool)
    (c : Bool → Bool) (j : Bool → Bool → Bool)
    (hcross : ∀ a, v (Form.cross a) = c (v a)) (hc : ∀ b, c b ≠ b)
    (hbeside : ∀ a b, v (Form.beside a b) = j (v a) (v b))
    (hunit : ∀ a, j (v Form.blank) a = a) (hcomm : ∀ a b, j a b = j b a) (hidem : ∀ a, j a a = a) :
    (v Form.blank = false ∧ v = value) ∨ (v Form.blank = true ∧ v = fun a => !value a) := by
  obtain ⟨hc', -⟩ := on_two_sides_the_crossing_that_changes_every_side_is_the_swap_and_undoes_itself c hc
  obtain ⟨hor, hand⟩ := a_join_with_the_empty_space_as_unit_order_free_and_idempotent_is_either_or_both j _ hunit hcomm hidem
  cases hb : v Form.blank
  · left
    refine ⟨rfl, funext fun a => ?_⟩
    have hj := hor hb
    induction a with
    | blank => exact hb
    | cross a ih => rw [hcross, hc', ih]; rfl
    | beside a b iha ihb => rw [hbeside, hj, iha, ihb]; rfl
  · right
    refine ⟨rfl, funext fun a => ?_⟩
    have hj := hand hb
    induction a with
    | blank => exact hb
    | cross a ih => rw [hcross, hc', ih]; simp [value]
    | beside a b iha ihb => rw [hbeside, hj, iha, ihb]; simp [value]

/-- **5. And under such a reading, two forms calculate to each other exactly when they read alike:** the calculus's
equations are the reading's, so the two initials (calling and crossing) and every calculation follow. -/
theorem under_such_a_reading_two_forms_calculate_to_each_other_exactly_when_they_read_alike (v : Form → Bool)
    (c : Bool → Bool) (j : Bool → Bool → Bool)
    (hcross : ∀ a, v (Form.cross a) = c (v a)) (hc : ∀ b, c b ≠ b)
    (hbeside : ∀ a b, v (Form.beside a b) = j (v a) (v b))
    (hunit : ∀ a, j (v Form.blank) a = a) (hcomm : ∀ a b, j a b = j b a) (hidem : ∀ a, j a a = a)
    (a b : Form) : Calculates a b ↔ v a = v b := by
  rw [APFSib.LawsOfFormChapters2To5.two_forms_calculate_to_each_other_exactly_when_they_have_one_value]
  rcases a_reading_by_two_sides_and_presence_is_the_value_or_its_mirror v c j hcross hc hbeside hunit hcomm hidem with
    ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · constructor
    · intro h; simp [h]
    · intro h; simpa using h

end APFSib.CalculusFromTwoSides
