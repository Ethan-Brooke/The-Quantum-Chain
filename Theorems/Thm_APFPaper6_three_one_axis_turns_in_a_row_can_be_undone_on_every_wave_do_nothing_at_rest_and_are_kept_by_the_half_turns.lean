/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_three_one_axis_turns_in_a_row_can_be_undone_on_every_wave_do_nothing_at_rest_and_are_kept_by_the_half_turns
title: Three of the published conditions, in their wave form, for our step: three one-axis turns in a row can be undone on every wave, do nothing at rest, and are kept by the half turns about the three axes
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:13 HST: "yes", to this seat's question "Shall I start on the last gap, by
 typing their conditions as statements about a rule with parts in a ring, so their count of solutions
 can be checked against ours in Lean?". Def_APFPaper6_AWaysNumberWithPartsInAnyRing and the theorem file
 of pass 159. The published conditions: G. M. D'Ariano and P. Perinotti, arXiv 1306.1934v2, section II and
 eqs. 17 to 19 and the text after eq. 33, read on the page (notes of passes 154, 155).
consumes_inputs: none.
standing: PROVED, for the numbers of this seat's definition files, with parts in any commutative ring.
 Nothing here is derived from the declared inputs. These are statements about OUR step only. The
 published conditions as statements about ANY step on the eight corners are NOT typed here.
statement: p and q stand for the cosines and sines of the wave numbers a hop; the step on a wave is the
 turn about the third unit, times the turn about the second, times the turn about the first.
 (three_one_axis_turns_in_a_row_are_undone_by_the_reverse_turns_in_the_reverse_order) the three reverse
 turns in the reverse order, before or after the step, give the product of the three (p squared plus q
 squared), and nothing in the other three parts.
 (at_rest_three_one_axis_turns_in_a_row_do_nothing) with no wave number the step is one.
 (a_half_turn_about_an_axis_keeps_three_one_axis_turns_in_a_row) the unit of an axis, times the step, is
 the step with the wave numbers along the other two axes reversed, times that unit. For each axis.
reading: by hand, this seat's. The first is the wave form of their condition that the step can be undone
 and keeps the weight (their eq. 17) when p squared plus q squared is one; the second of their eq. 19;
 the third of their isotropy for the group of half turns, with the units as the relabelling.
not_claimed: their conditions for any step; their count of solutions; that the wave form and their form
 on the lattice are the same thing (by hand); the third turns about the diagonals; locality, the same
 pieces everywhere, and nothing staying in place, which are in how the step is built and are not typed.
-/
import Definitions.Def_APFPaper6_AWaysNumberWithPartsInAnyRing
import Theorems.Thm_APFPaper6_with_parts_in_any_ring_the_ruling_forces_square_sides_and_three_records_on_any_wave_have_the_published_coefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

theorem three_one_axis_turns_in_a_row_are_undone_by_the_reverse_turns_in_the_reverse_order
    (p1 q1 p2 q2 p3 q3 : K) :
    qmulK (qmulK (⟨p1, q1, 0, 0⟩ : NumK K) (qmulK ⟨p2, 0, q2, 0⟩ ⟨p3, 0, 0, q3⟩))
        (qmulK ⟨p3, 0, 0, -q3⟩ (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩))
        = ⟨(p1 * p1 + q1 * q1) * (p2 * p2 + q2 * q2) * (p3 * p3 + q3 * q3), 0, 0, 0⟩
      ∧ qmulK (qmulK (⟨p3, 0, 0, -q3⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩))
        (qmulK ⟨p1, q1, 0, 0⟩ (qmulK ⟨p2, 0, q2, 0⟩ ⟨p3, 0, 0, q3⟩))
        = ⟨(p1 * p1 + q1 * q1) * (p2 * p2 + q2 * q2) * (p3 * p3 + q3 * q3), 0, 0, 0⟩ := by
  constructor <;> ext <;> simp only [qmulK] <;> ring

theorem at_rest_three_one_axis_turns_in_a_row_do_nothing :
    qmulK (⟨1, 0, 0, -0⟩ : NumK K) (qmulK ⟨1, 0, -0, 0⟩ ⟨1, -0, 0, 0⟩) = ⟨1, 0, 0, 0⟩ := by
  ext <;> simp only [qmulK] <;> ring

theorem a_half_turn_about_an_axis_keeps_three_one_axis_turns_in_a_row
    (p1 q1 p2 q2 p3 q3 : K) :
    qmulK (unitK 0) (qmulK (⟨p3, 0, 0, -q3⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩))
        = qmulK (qmulK ⟨p3, 0, 0, q3⟩ (qmulK ⟨p2, 0, q2, 0⟩ ⟨p1, -q1, 0, 0⟩)) (unitK 0)
      ∧ qmulK (unitK 1) (qmulK (⟨p3, 0, 0, -q3⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩))
        = qmulK (qmulK ⟨p3, 0, 0, q3⟩ (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, q1, 0, 0⟩)) (unitK 1)
      ∧ qmulK (unitK 2) (qmulK (⟨p3, 0, 0, -q3⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩))
        = qmulK (qmulK ⟨p3, 0, 0, -q3⟩ (qmulK ⟨p2, 0, q2, 0⟩ ⟨p1, q1, 0, 0⟩)) (unitK 2) := by
  obtain ⟨u0, u1, u2⟩ := the_three_units (K := K)
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [qmulK, u0, u1, u2] <;> ring

end APFPaper6.TurnRuleK
