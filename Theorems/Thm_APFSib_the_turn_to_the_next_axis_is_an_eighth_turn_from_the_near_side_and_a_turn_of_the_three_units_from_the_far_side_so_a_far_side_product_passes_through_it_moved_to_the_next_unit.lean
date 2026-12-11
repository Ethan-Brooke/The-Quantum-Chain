/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_turn_to_the_next_axis_is_an_eighth_turn_from_the_near_side_and_a_turn_of_the_three_units_from_the_far_side_so_a_far_side_product_passes_through_it_moved_to_the_next_unit
title: The unjoined pair, joined. On the world of marks the turn to the next axis is an eighth turn from the
 near side and a turn of the three units from the far side; so a product from the far side passes through
 it with its last three parts moved round by one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 18:35 Pacific: "Do both", to this seat's Next
 line: the index, and why the turn to the next axis lets the far side through in one reading and not in the
 other. A direction; not a ruling. ON FILE AND FOUND BY THE LOOKS. The builder's definition of the turn to
 the next axis on the world of marks (relay), imported and not changed. His file of 20 November: a product
 from the far side passes through both tables of the rule with three directions. This seat's file of 3
 December: the turn in place by the grid's unit goes with the turn to the next axis, and the product by
 the unit from the far side does not. The tree was searched for the turn to the next axis set against a
 product, and for the number of four ones; no file has the statements below.
status: PROVED, of SUPPLIED data: the builder's turn to the next axis on the world of marks and the grid's
 product on four whole parts. Arithmetic. No definition is added.
statement: in words.
 1. The turn to the next axis lets every product from the far side through, with the far-side number's
    last three parts moved round by one.
 2. Twice the turn to the next axis is the product by one-less-the-unit from the near side and by the
    number of four ones from the far side.
 3. Passing the number of four ones, each unit becomes another: the first the third, the second the first,
    the third the second.
 4. A product from the far side passes through the turn to the next axis unchanged exactly when its last
    three parts are equal.
 5. Three turns to the next axis bring a far-side number back to where it was.
 6. So a field rewritten from the far side, by a number of its own at each place, passes through the turn
    to the next axis with each of those numbers moved round by one.
 7. A product from the near side by a number with only its first two parts passes through the turn to the
    next axis unchanged. So the number one-and-three-units passes through it unchanged from the near side,
    and from the far side it comes through as one and three of the third unit.
note: What it shows. The two readings do not disagree. Read part for part on the world of marks, the turn
 to the next axis does two things at once: an eighth turn from the near side, and from the far side the
 turn that carries each of the three units to another (statements 2 and 3). The first is the kind of thing
 the builder's tables do, and a product from the far side passes through it by associativity. The second
 is why a product from the far side does not come through unchanged: it comes through moved to the next
 unit (statement 1), and unchanged only when it treats the three units alike (statement 4). So on this
 reading the far side's three units go round with the three axes, and they are back after three turns
 (statement 5). WHAT IT DOES NOT SHOW. That the builder's tables of 20 November are the near-side half of
 this turn: his definition of the six headings is not read here, and no statement joins the two typed
 worlds. That the order in which the units go round is forced: it is the hand again. That any of this is
 under the six ends: the walk under the ends does not reach the turn to the next axis. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheTurnToTheNextAxis

open APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- **1. The turn to the next axis lets every product from the far side through, with the far-side number's
last three parts moved round by one.** -/
theorem the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one
    (q : Num4) (a b c d : ℤ) :
    relay (qmul q ⟨a, b, c, d⟩) = qmul (relay q) ⟨a, c, d, b⟩ := by
  ext <;> simp only [relay, qmul] <;> ring

/-- **2. Twice the turn to the next axis is the product by one-less-the-unit from the near side and by the
number of four ones from the far side.** -/
theorem twice_the_turn_to_the_next_axis_is_the_product_by_one_less_the_unit_from_the_near_side_and_by_the_number_of_four_ones_from_the_far_side
    (q : Num4) :
    qmul (qmul ⟨1, -1, 0, 0⟩ q) ⟨1, 1, 1, 1⟩ =
      ⟨2 * (relay q).r, 2 * (relay q).x, 2 * (relay q).y, 2 * (relay q).z⟩ := by
  ext <;> simp only [relay, qmul] <;> ring

/-- **3. Passing the number of four ones, each unit becomes another: the first the third, the second the
first, the third the second.** -/
theorem passing_the_number_of_four_ones_the_first_unit_becomes_the_third_the_second_the_first_and_the_third_the_second :
    qmul ⟨0, 1, 0, 0⟩ ⟨1, 1, 1, 1⟩ = qmul ⟨1, 1, 1, 1⟩ ⟨0, 0, 0, 1⟩ ∧
      qmul ⟨0, 0, 1, 0⟩ ⟨1, 1, 1, 1⟩ = qmul ⟨1, 1, 1, 1⟩ ⟨0, 1, 0, 0⟩ ∧
      qmul ⟨0, 0, 0, 1⟩ ⟨1, 1, 1, 1⟩ = qmul ⟨1, 1, 1, 1⟩ ⟨0, 0, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp [qmul])

/-- **4. A product from the far side passes through the turn to the next axis unchanged exactly when its
last three parts are equal.** -/
theorem a_product_from_the_far_side_passes_through_the_turn_to_the_next_axis_unchanged_exactly_when_its_last_three_parts_are_equal
    (v : Num4) :
    (∀ q : Num4, relay (qmul q v) = qmul (relay q) v) ↔ (v.x = v.y ∧ v.y = v.z) := by
  constructor
  · intro h
    have e := h ⟨1, 0, 0, 0⟩
    have er := congrArg Num4.r e
    have ez := congrArg Num4.z e
    simp only [relay, qmul] at er ez
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ q
    obtain ⟨r, x, y, z⟩ := v
    dsimp only at h1 h2
    subst h1
    subst h2
    exact the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one
      q r x x x

/-- **5. Three turns to the next axis bring a far-side number back to where it was.** -/
theorem three_turns_to_the_next_axis_bring_a_far_side_number_back_to_where_it_was
    (q : Num4) (a b c d : ℤ) :
    relay (relay (relay (qmul q ⟨a, b, c, d⟩))) = qmul (relay (relay (relay q))) ⟨a, b, c, d⟩ := by
  rw [the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one,
    the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one,
    the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one]

/-- **6. So a field rewritten from the far side, by a number of its own at each place, passes through the
turn to the next axis with each of those numbers moved round by one.** -/
theorem a_field_rewritten_from_the_far_side_place_by_place_passes_through_the_turn_to_the_next_axis_with_each_number_moved_round_by_one
    (F G : V3 → Num4) (p : V3) :
    relay (qmul (F p) (G p)) = qmul (relay (F p)) ⟨(G p).r, (G p).y, (G p).z, (G p).x⟩ :=
  the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one
    (F p) (G p).r (G p).x (G p).y (G p).z

/-- **7. A product from the near side by a number with only its first two parts passes through the turn to
the next axis unchanged; the number one-and-three-units, from the far side, comes through as one and three
of the third unit.** -/
theorem a_product_from_the_near_side_by_a_number_with_only_its_first_two_parts_passes_through_the_turn_to_the_next_axis_unchanged_and_one_and_three_units_from_the_far_side_comes_through_on_the_third_unit
    (q : Num4) (a b : ℤ) :
    relay (qmul ⟨a, b, 0, 0⟩ q) = qmul ⟨a, b, 0, 0⟩ (relay q) ∧
      relay (qmul q ⟨1, 3, 0, 0⟩) = qmul (relay q) ⟨1, 0, 0, 3⟩ := by
  constructor
  · ext <;> simp only [relay, qmul] <;> ring
  · exact the_turn_to_the_next_axis_lets_every_product_from_the_far_side_through_with_its_last_three_parts_moved_round_by_one
      q 1 3 0 0

end APFSib.TheTurnToTheNextAxis
