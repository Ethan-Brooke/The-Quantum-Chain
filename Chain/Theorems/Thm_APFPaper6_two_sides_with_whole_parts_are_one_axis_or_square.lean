/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_two_sides_with_whole_parts_are_one_axis_or_square
title: Two sides whose parts are whole numbers lie along one axis or are square to each other, so with whole parts no angle between sides is left free; and on the grid each corner is a quarter turn about the third axis
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 07:55 HST: "Let’s answer that question by building out the lean proofs.".
 Def_APFPaper6_TurnRule3 (pass 61: a way's number with four whole parts, multiplied as quaternions are;
 this seat's choice, NOT RULED). The companion file of this pass,
 Thm_APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square.
 This seat's note of pass 155 (the published family with one free angle; arXiv 1306.1934v2).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED, for the numbers of Def_APFPaper6_TurnRule3. Nothing here is
 derived from the declared inputs. That a way's number has four whole parts is SUPPLIED.
statement:
 (two_whole_unit_directions_are_one_axis_or_square) For two directions with whole parts, each of length
 one, their product is one, minus one, or nothing.
 (the_two_products_of_two_sides) For any two directions a and c, the two products of the numbers along
 them have first part minus the product of the directions, and their other three parts are opposite. So
 the two products are opposite exactly when the product of the directions is nothing.
 (on_the_grid_a_corner_is_a_quarter_turn_about_the_third_axis) For the three unit numbers of the grid:
 one plus the third carries the first to the second and the second to minus the first; one plus the
 first carries the second to the third; one plus the second carries the third to the first.
reading: by hand, this seat's. The family of pass 155 has two sides at a free angle; that angle needs
 parts that are not whole.
not_claimed: that a way's number has whole parts; that the sides of the rule on file are these numbers
 (by hand in the note of this pass; not typed); anything about rates.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace APFPaper6.TurnRule3

theorem two_whole_unit_directions_are_one_axis_or_square (a c : V3)
    (ha : dot a a = 1) (hc : dot c c = 1) :
    dot a c = 1 ∨ dot a c = -1 ∨ dot a c = 0 := by
  simp only [dot] at ha hc ⊢
  have key : (a.x * c.x + a.y * c.y + a.z * c.z) ^ 2
      + ((a.x * c.y - a.y * c.x) ^ 2 + (a.y * c.z - a.z * c.y) ^ 2
        + (a.x * c.z - a.z * c.x) ^ 2) = 1 := by
    linear_combination (c.x * c.x + c.y * c.y + c.z * c.z) * ha + hc
  have hcross : 0 ≤ (a.x * c.y - a.y * c.x) ^ 2 + (a.y * c.z - a.z * c.y) ^ 2
      + (a.x * c.z - a.z * c.x) ^ 2 := by positivity
  generalize a.x * c.x + a.y * c.y + a.z * c.z = d at key ⊢
  have h1 : d ≤ 1 := by nlinarith
  have h2 : -1 ≤ d := by nlinarith
  clear ha hc key hcross
  omega

theorem the_two_products_of_two_sides (a c : V3) :
    (qmul (along 0 1 a) (along 0 1 c)).r = -(dot a c)
      ∧ (qmul (along 0 1 c) (along 0 1 a)).r = -(dot a c)
      ∧ (qmul (along 0 1 a) (along 0 1 c)).x = -(qmul (along 0 1 c) (along 0 1 a)).x
      ∧ (qmul (along 0 1 a) (along 0 1 c)).y = -(qmul (along 0 1 c) (along 0 1 a)).y
      ∧ (qmul (along 0 1 a) (along 0 1 c)).z = -(qmul (along 0 1 c) (along 0 1 a)).z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [qmul, along, dot] <;> ring

theorem on_the_grid_a_corner_is_a_quarter_turn_about_the_third_axis :
    qmul ⟨1, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩ = qmul ⟨0, 0, 1, 0⟩ ⟨1, 0, 0, 1⟩
      ∧ qmul ⟨1, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩ = qmul ⟨0, -1, 0, 0⟩ ⟨1, 0, 0, 1⟩
      ∧ qmul ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = qmul ⟨0, 0, 0, 1⟩ ⟨1, 1, 0, 0⟩
      ∧ qmul ⟨1, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ = qmul ⟨0, 1, 0, 0⟩ ⟨1, 0, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> norm_num [qmul]

end APFPaper6.TurnRule3
