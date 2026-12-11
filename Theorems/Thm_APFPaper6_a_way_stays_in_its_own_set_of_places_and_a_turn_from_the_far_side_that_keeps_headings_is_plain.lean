/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_way_stays_in_its_own_set_of_places_and_a_turn_from_the_far_side_that_keeps_headings_is_plain
title: Under the rule now on file with three directions: one round moves a way two hops along the first axis, two along the last, and none or two along the middle; so after two rounds a way is a whole number of fours from its start along the first and the last axis and a whole number of twos along the middle; and a product from the far side keeps the two headings of the first axis apart exactly when the multiplier has a plain part and a first part only
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 15:31 HST, to this seat's question "Shall I take the hands next?":
 "Yes". A direction; no ruling. Def_APFPaper6_TotalsOverWaysByEndHeading3 (pass 119), whose roundEnd is
 the place where a way through one round ends. His ruling of 2026-11-19 13:31 HST, affirmed
 2026-11-20 15:25 HST, that at a place with three directions a way holds one two-part number and
 nothing more. Thm_APFPaper6_the_partners_of_a_wave (pass 77), where the waves of the two hands are
 typed; Thm_APFPaper6_a_place_is_a_two_component_carrier (pass 81), where the common quarter turn is
 the product from the far side with the unit of the first part and passes through every table.
consumes_inputs: none.
statement: on the grid world's own data with three directions, for the rule now on file.
 (one_round_moves_a_way_two_hops_along_the_first_and_the_last_axis_and_none_or_two_along_the_middle)
 for every place and every choice of signs, the place where the way through one round ends is two
 hops on or two hops back along the first axis, the same along the last, and two back, none or two on
 along the middle.
 (after_two_rounds_a_way_is_fours_from_its_start_along_the_first_and_last_axis_and_twos_along_the_middle)
 after two rounds the first and the last part of the place differ from the start's by a whole number
 of fours, and the middle part by a whole number of twos.
 (a_product_from_the_far_side_keeps_the_two_headings_apart_exactly_when_it_is_plain) for a four-part
 number r: the product of every number with a plain part and a first part only, times r, again has a
 plain part and a first part only, and the product of every number with a second and a third part
 only, times r, again has a second and a third part only, exactly when r has a plain part and a first
 part only. A number with a plain part and a first part only is what the heading plus x holds, and one
 with a second and a third part only is what the heading minus x holds (onFirstAxis, pass 74).
reading: places fall into sets that two rounds never join: the first and last parts counted in fours
 and the middle part in twos, which is thirty-two sets. BY HAND AND BY MACHINE each set carries one
 long wave of each hand, a quarter turn a hop apart along the middle axis. The last theorem is the
 typed part of: nothing done alike at every place tells the two hands apart. It is typed for products
 from the far side only.
not_claimed: the count thirty-two as a typed statement, or that every place of a set is reached: by
 machine on a wrapped grid of eight. The two hands on each set: by hand and by machine. That every map
 of a number at one place which passes through every record is plain: by machine, a family of two.
 That the rule on file is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TotalsOverWaysByEndHeading3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One round moves a way two hops along the first axis, two along the last, and none or two along
the middle. -/
theorem one_round_moves_a_way_two_hops_along_the_first_and_the_last_axis_and_none_or_two_along_the_middle
    (a : V3) (s1 s2 s4 s5 : Bool) :
    ((roundEnd a s1 s2 s4 s5).x = a.x + 2 ∨ (roundEnd a s1 s2 s4 s5).x = a.x - 2) ∧
      ((roundEnd a s1 s2 s4 s5).z = a.z + 2 ∨ (roundEnd a s1 s2 s4 s5).z = a.z - 2) ∧
      ((roundEnd a s1 s2 s4 s5).y = a.y - 2 ∨ (roundEnd a s1 s2 s4 s5).y = a.y ∨
        (roundEnd a s1 s2 s4 s5).y = a.y + 2) := by
  cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;>
    simp [roundEnd, stepTo3, headX, headY, headZ, headVec] <;> omega

/-- After two rounds a way is a whole number of fours from its start along the first and the last
axis and a whole number of twos along the middle. -/
theorem after_two_rounds_a_way_is_fours_from_its_start_along_the_first_and_last_axis_and_twos_along_the_middle
    (a : V3) (s1 s2 s4 s5 t1 t2 t4 t5 : Bool) :
    ((roundEnd (roundEnd a s1 s2 s4 s5) t1 t2 t4 t5).x - a.x) % 4 = 0 ∧
      ((roundEnd (roundEnd a s1 s2 s4 s5) t1 t2 t4 t5).z - a.z) % 4 = 0 ∧
      ((roundEnd (roundEnd a s1 s2 s4 s5) t1 t2 t4 t5).y - a.y) % 2 = 0 := by
  have h1 :=
    one_round_moves_a_way_two_hops_along_the_first_and_the_last_axis_and_none_or_two_along_the_middle
      a s1 s2 s4 s5
  have h2 :=
    one_round_moves_a_way_two_hops_along_the_first_and_the_last_axis_and_none_or_two_along_the_middle
      (roundEnd a s1 s2 s4 s5) t1 t2 t4 t5
  omega

/-- A product from the far side keeps the two headings of the first axis apart exactly when the
multiplier has a plain part and a first part only. -/
theorem a_product_from_the_far_side_keeps_the_two_headings_apart_exactly_when_it_is_plain
    (r : Num4) :
    ((∀ a b : ℤ, (qmul ⟨a, b, 0, 0⟩ r).y = 0 ∧ (qmul ⟨a, b, 0, 0⟩ r).z = 0) ∧
        (∀ c d : ℤ, (qmul ⟨0, 0, c, d⟩ r).r = 0 ∧ (qmul ⟨0, 0, c, d⟩ r).x = 0)) ↔
      (r.y = 0 ∧ r.z = 0) := by
  constructor
  · intro h
    have h1 := h.1 1 0
    simp only [qmul] at h1
    constructor <;> omega
  · intro h
    obtain ⟨hy, hz⟩ := h
    refine ⟨fun a b => ?_, fun c d => ?_⟩ <;> simp only [qmul, hy, hz] <;> constructor <;> ring

end APFPaper6.TurnRule3
