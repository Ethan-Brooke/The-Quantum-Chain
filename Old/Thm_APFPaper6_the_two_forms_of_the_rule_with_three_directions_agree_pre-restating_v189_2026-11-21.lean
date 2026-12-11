/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_two_forms_of_the_rule_with_three_directions_agree
title: The two forms of the turn rule with three directions give the same totals: the form that carries the heading as a frame of three directions (pass 61) and the form with the six headings named (pass 62) agree on every right-handed frame of the grid; so the frame form does not depend on the second direction of its frame, and its spread is the one typed in pass 62
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 08:06 HST (10:06 by his clock): "proceed", to this seat's "The next step is
 still typing that the two forms of the three-direction rule agree, then the weight's spread."
 Def_APFPaper6_TurnRule3 (pass 61: the frame form). Def_APFPaper6_TurnRule3Headings (pass 62: the six
 headings named). Thm_APFPaper6_the_rate_with_three_directions (pass 62: the spread in closed form for the
 six-heading form). The note on pass 62 listed this agreement as not typed.
consumes_inputs: none.
statement: (the_frame_form_is_the_six_heading_form_on_each_frame) for each of the twenty-four right-handed
 frames of the grid, written out, the frame form's total from any place is the six-heading form's total
 at the frame's first direction. (the_two_forms_agree) the same said once: for a heading and a second
 heading square to it, the frame form on the frame they make is the six-heading form at the first.
 (the_frame_total_does_not_depend_on_the_second_direction) two frames with the same first direction give
 the same total. (turn3_spread_over_the_six_headings) the frame form's spread from the start, added over
 one frame at each of the six headings: twenty-seven times the first part is twice the squared length of
 p times (5 to the t times (9 t squared + 12 t + 5), less 5 or plus 5 as t is even or odd), and the other
 three parts are nothing. (the_turn3_spread_is_round) two directions of the same squared length have the
 same spread.
reading: the rule of pass 61 and the rule whose rate was typed in pass 62 are one rule. A third of a hop a
 record is now typed for the rule as pass 61 wrote it.
not_claimed: anything for a left-handed frame, where the frame form is the mirror rule; that this is the
 ledger's rule; that a way's number has four whole parts; the spread of the weight; the speed of light.
-/
import Definitions.Def_APFPaper6_TurnRule3Headings
import Theorems.Thm_APFPaper6_the_rate_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- On each of the twenty-four right-handed frames of the grid, the frame form of the rule and the
six-heading form give the same total. -/
theorem the_frame_form_is_the_six_heading_form_on_each_frame (t : ℕ) (f : V3 → ℤ) :
    (∀ a : V3, turnTotal3 t f a ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = turnTotal6 t f a Heading.px) ∧
    (∀ a : V3, turnTotal3 t f a ⟨1, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, -1⟩ = turnTotal6 t f a Heading.px) ∧
    (∀ a : V3, turnTotal3 t f a ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ = turnTotal6 t f a Heading.px) ∧
    (∀ a : V3, turnTotal3 t f a ⟨1, 0, 0⟩ ⟨0, 0, -1⟩ ⟨0, 1, 0⟩ = turnTotal6 t f a Heading.px) ∧
    (∀ a : V3, turnTotal3 t f a ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩ = turnTotal6 t f a Heading.mx) ∧
    (∀ a : V3, turnTotal3 t f a ⟨-1, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ = turnTotal6 t f a Heading.mx) ∧
    (∀ a : V3, turnTotal3 t f a ⟨-1, 0, 0⟩ ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ = turnTotal6 t f a Heading.mx) ∧
    (∀ a : V3, turnTotal3 t f a ⟨-1, 0, 0⟩ ⟨0, 0, -1⟩ ⟨0, -1, 0⟩ = turnTotal6 t f a Heading.mx) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, -1⟩ = turnTotal6 t f a Heading.py) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 1, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 0, 1⟩ = turnTotal6 t f a Heading.py) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ = turnTotal6 t f a Heading.py) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 1, 0⟩ ⟨0, 0, -1⟩ ⟨-1, 0, 0⟩ = turnTotal6 t f a Heading.py) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, -1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = turnTotal6 t f a Heading.my) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, -1, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 0, -1⟩ = turnTotal6 t f a Heading.my) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩ = turnTotal6 t f a Heading.my) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, -1, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ = turnTotal6 t f a Heading.my) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = turnTotal6 t f a Heading.pz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩ ⟨0, -1, 0⟩ = turnTotal6 t f a Heading.pz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 0⟩ = turnTotal6 t f a Heading.pz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨1, 0, 0⟩ = turnTotal6 t f a Heading.pz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩ = turnTotal6 t f a Heading.mz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, -1⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ = turnTotal6 t f a Heading.mz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, -1⟩ ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ = turnTotal6 t f a Heading.mz) ∧
    (∀ a : V3, turnTotal3 t f a ⟨0, 0, -1⟩ ⟨0, -1, 0⟩ ⟨-1, 0, 0⟩ = turnTotal6 t f a Heading.mz) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> rfl
  | succ k ih =>
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23⟩ := ih
    have hm : ∀ z : ℤ, z + -1 = z - 1 := fun z => by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;>
      · simp only [turnTotal3, turnTotal6, add_zero, sub_zero, neg_zero, neg_neg, sub_neg_eq_add, hm,
          e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]
        ext <;> simp only [plus5, qmul, along] <;> ring

/-- The two forms of the rule agree: for a heading and a second direction square to it, the frame form
on the frame they make is the six-heading form at that heading. -/
theorem the_two_forms_agree (t : ℕ) (f : V3 → ℤ) (a : V3) (H S : Heading)
    (hd : dot (headVec H) (headVec S) = 0) :
    turnTotal3 t f a (headVec H) (headVec S) (cross (headVec H) (headVec S)) = turnTotal6 t f a H := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23⟩ := the_frame_form_is_the_six_heading_form_on_each_frame t f
  cases H <;> cases S
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd
  · simpa [headVec, cross] using e0 a
  · simpa [headVec, cross] using e1 a
  · simpa [headVec, cross] using e2 a
  · simpa [headVec, cross] using e3 a
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd
  · simpa [headVec, cross] using e4 a
  · simpa [headVec, cross] using e5 a
  · simpa [headVec, cross] using e6 a
  · simpa [headVec, cross] using e7 a
  · simpa [headVec, cross] using e8 a
  · simpa [headVec, cross] using e9 a
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd
  · simpa [headVec, cross] using e10 a
  · simpa [headVec, cross] using e11 a
  · simpa [headVec, cross] using e12 a
  · simpa [headVec, cross] using e13 a
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd
  · simpa [headVec, cross] using e14 a
  · simpa [headVec, cross] using e15 a
  · simpa [headVec, cross] using e16 a
  · simpa [headVec, cross] using e17 a
  · simpa [headVec, cross] using e18 a
  · simpa [headVec, cross] using e19 a
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd
  · simpa [headVec, cross] using e20 a
  · simpa [headVec, cross] using e21 a
  · simpa [headVec, cross] using e22 a
  · simpa [headVec, cross] using e23 a
  · simp [dot, headVec] at hd
  · simp [dot, headVec] at hd

/-- So the frame form does not depend on which second direction the frame is made with. -/
theorem the_frame_total_does_not_depend_on_the_second_direction (t : ℕ) (f : V3 → ℤ) (a : V3)
    (H S S' : Heading) (hd : dot (headVec H) (headVec S) = 0) (hd' : dot (headVec H) (headVec S') = 0) :
    turnTotal3 t f a (headVec H) (headVec S) (cross (headVec H) (headVec S)) =
      turnTotal3 t f a (headVec H) (headVec S') (cross (headVec H) (headVec S')) := by
  rw [the_two_forms_agree t f a H S hd, the_two_forms_agree t f a H S' hd']

/-- The frame form's spread from the start, added over one frame at each of the six headings. -/
theorem turn3_spread_over_the_six_headings (t : ℕ) (p : V3) :
    27 * ((turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).r) =
        2 * dot p p * (5 ^ t * (9 * t ^ 2 + 12 * t + 5) - 5 * (-1) ^ t) ∧
      (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).x +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).x +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).x +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).x +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).x +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).x = 0 ∧
      (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).y +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).y +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).y +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).y +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).y +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).y = 0 ∧
      (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).z +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).z +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).z +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).z +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).z +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).z = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23⟩ := the_frame_form_is_the_six_heading_form_on_each_frame t (fun v => (dot p v) ^ 2)
  rw [e0 ⟨0, 0, 0⟩, e4 ⟨0, 0, 0⟩, e10 ⟨0, 0, 0⟩, e14 ⟨0, 0, 0⟩, e16 ⟨0, 0, 0⟩, e20 ⟨0, 0, 0⟩]
  exact turn6_spread_over_the_six_headings t p

/-- So the frame form's spread is round: two directions of the same squared length have the same spread. -/
theorem the_turn3_spread_is_round (t : ℕ) (p q : V3) (h : dot p p = dot q q) :
    (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).r +
        (turnTotal3 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).r =
      (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).r +
        (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -1⟩).r +
        (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨0, -1, 0⟩ ⟨0, 0, 1⟩ ⟨-1, 0, 0⟩).r +
        (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).r +
        (turnTotal3 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ ⟨1, 0, 0⟩ ⟨0, -1, 0⟩).r := by
  have h1 := (turn3_spread_over_the_six_headings t p).1
  have h2 := (turn3_spread_over_the_six_headings t q).1
  rw [h] at h1
  linarith

end APFPaper6.TurnRule3
