/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_the_gauge_principle_from_the_carrying_a_carrying_that_goes_with_the_knock_renamed_by_knocks_place_by_place_goes_with_it_again_and_the_side_is_fixed_only_past_the_first_heading
title: The gauge principle from the carrying. A carrying that goes with the knock, renamed by knocks place by
 place, goes with it again; the side is fixed only past the first heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 21:36 Pacific: "Yes", to this seat's question:
 shall I try to derive the gauge principle itself, so row 441 rests on the chain alone? A direction; not a
 ruling. His ruling of 20 November 13:28 HST, "Yes and yes", the second yes to "Does a way's carrying go with the
 quarter turn?" (Sib's chain index, the rulings table). Read here of four-part numbers, with the quarter turn the
 knock: the product by the unit from the near side (row 417, statement 4). Call 28 (record 121): a link's number
 is the number of the tally of ways it carries. Row 441. Sib, MSG 155 and MSG 161: in both seats' typed worlds the
 links' numbers are on their first two parts, and links and knock sit on one side.
status: PROVED. No definition is added. Said of the grid's numbers and product, the turn in place, and a tally's
 number.
statement: in words. "Goes with the knock": a carrying C with C (knock x) = knock (C x).
 1. The gauge principle, from the carrying. A carrying that goes with the knock, renamed by knocks at its two
    ends, goes with the knock again; and it is the carrying with the two ends' knocks added, on the knock's side.
 2. A product from the far side goes with the knock, whatever the number.
 3. A product from the near side goes with the knock exactly when the number is on the first heading.
 4. So one rule for every link's tally that goes with the knock is the far side: every tally's number goes with
    it from the far side; a tally of one way on the second heading does not, from the near side.
 5. The knock four times is no turn.
 6. A loop's carrying is unchanged by renaming at its place: a carrying that goes with the knock, renamed by
    knocks at a place it leaves and comes back to, is itself.
 7. On the first heading both sides go with the knock, and the two products differ unless the number's second
    part is zero.
note: What it shows. The gauge principle is not a further premise: from the ruling of 20 November 13:28, every
 carrying goes with the knock, and then renaming by knocks place by place takes carryings to carryings, adds the
 ends' knocks on the knock's side, and leaves every loop's carrying as it was (1, 6). A CORRECTION OF ROW 441'S
 NOTE. Row 441 read "links carry a knock done place by place" as "the renamed link is again a product from the
 link's own side", and from that put links on the knock's side. On the ruled reading, a far-side link also carries
 the renaming: it picks up the ends' knocks on the knock's side and still goes with the knock (1, 2). So row
 441's statements stand, and its note's "so a loop's turn acts from the knock's side" does not follow. WHAT THE
 CARRYING DOES FIX. A link whose tally has ways on the second heading goes with the knock only from the far side
 (3, 4). A link on the first heading goes with it from either side, and the two differ (7). So the side of a
 first-heading link, and of the circle's turns, is not fixed by the carrying. Under one rule for every link, it is
 the far side; in both seats' typed worlds, whose links are on the first heading, links sit on the knock's side.
 BY HAND, NOT TYPED: on the far side a unit number acts on the carrier as a turn of determinant one, and the
 knock's renamings as phases; the two together are the shape of a phase on one side and a three-axis turn on the
 other. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFPaper5.TheGaugePrincipleFromTheCarrying

open APFPaper6.TurnRule3 APFSib.UnitWays

/-- **1. The gauge principle, from the carrying.** A carrying that goes with the knock, renamed by knocks at its
two ends, goes with the knock again; and it is the carrying with the two ends' knocks added, on the knock's side. -/
theorem a_carrying_that_goes_with_the_knock_renamed_by_knocks_at_its_ends_goes_with_it_again
    (C : Num4 → Num4) (hC : ∀ x, C (turnInPlace ⟨0, 1, 0, 0⟩ x) = turnInPlace ⟨0, 1, 0, 0⟩ (C x)) (a b : ℕ) :
    (∀ x, (turnInPlace ⟨0, 1, 0, 0⟩)^[a] (C ((turnInPlace ⟨0, 1, 0, 0⟩)^[b] (turnInPlace ⟨0, 1, 0, 0⟩ x))) =
        turnInPlace ⟨0, 1, 0, 0⟩ ((turnInPlace ⟨0, 1, 0, 0⟩)^[a] (C ((turnInPlace ⟨0, 1, 0, 0⟩)^[b] x)))) ∧
      ∀ x, (turnInPlace ⟨0, 1, 0, 0⟩)^[a] (C ((turnInPlace ⟨0, 1, 0, 0⟩)^[b] x)) =
        (turnInPlace ⟨0, 1, 0, 0⟩)^[a + b] (C x) := by
  have hc : Function.Commute C (turnInPlace ⟨0, 1, 0, 0⟩) := fun x => hC x
  have key : ∀ x, (turnInPlace ⟨0, 1, 0, 0⟩)^[a] (C ((turnInPlace ⟨0, 1, 0, 0⟩)^[b] x)) =
      (turnInPlace ⟨0, 1, 0, 0⟩)^[a + b] (C x) := by
    intro x
    rw [(hc.iterate_right b) x, ← Function.iterate_add_apply]
  refine ⟨fun x => ?_, key⟩
  rw [key, key, ← Function.iterate_succ_apply' (turnInPlace ⟨0, 1, 0, 0⟩), hC,
    ← Function.iterate_succ_apply (turnInPlace ⟨0, 1, 0, 0⟩)]

/-- **2. A product from the far side goes with the knock, whatever the number.** -/
theorem a_far_side_product_goes_with_the_knock (u x : Num4) :
    qmul (turnInPlace ⟨0, 1, 0, 0⟩ x) u = turnInPlace ⟨0, 1, 0, 0⟩ (qmul x u) := by
  simp only [turnInPlace, qmul, Num4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **3. A product from the near side goes with the knock exactly when the number is on the first heading.** -/
theorem a_near_side_product_goes_with_the_knock_exactly_on_the_first_heading (u : Num4) :
    (∀ x, qmul u (turnInPlace ⟨0, 1, 0, 0⟩ x) = turnInPlace ⟨0, 1, 0, 0⟩ (qmul u x)) ↔ u.y = 0 ∧ u.z = 0 := by
  constructor
  · intro h
    have h1 := h ⟨1, 0, 0, 0⟩
    obtain ⟨r, x, y, z⟩ := u
    simp only [turnInPlace, qmul, Num4.mk.injEq] at h1
    constructor <;> linarith [h1.2.2.1, h1.2.2.2]
  · rintro ⟨hy, hz⟩ x
    obtain ⟨r, a, y, z⟩ := u
    simp only at hy hz
    subst hy hz
    simp only [turnInPlace, qmul, Num4.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **4. So one rule for every link is the far side.** A link carries the number of a tally of ways (call 28).
Every tally's number goes with the knock from the far side; a tally of one way on the second heading does not,
from the near side. -/
theorem one_rule_for_every_links_tally_that_goes_with_the_knock_is_the_far_side :
    (∀ (n : Tally) (x : Num4), qmul (turnInPlace ⟨0, 1, 0, 0⟩ x) (numT n) =
        turnInPlace ⟨0, 1, 0, 0⟩ (qmul x (numT n))) ∧
      numT (single (false, false, false)) = ⟨0, 0, 1, 1⟩ ∧
      ¬ ∀ x, qmul (numT (single (false, false, false))) (turnInPlace ⟨0, 1, 0, 0⟩ x) =
        turnInPlace ⟨0, 1, 0, 0⟩ (qmul (numT (single (false, false, false))) x) := by
  have h1 : numT (single (false, false, false)) = ⟨0, 0, 1, 1⟩ := by ext <;> decide
  refine ⟨fun n x => a_far_side_product_goes_with_the_knock _ _, h1, fun h => ?_⟩
  have := (a_near_side_product_goes_with_the_knock_exactly_on_the_first_heading _).1 h
  rw [h1] at this
  simp at this

/-- **5. The knock four times is no turn.** -/
theorem the_knock_four_times_is_no_turn (x : Num4) : (turnInPlace ⟨0, 1, 0, 0⟩)^[4] x = x := by
  obtain ⟨r, a, y, z⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, turnInPlace, qmul, Num4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **6. A loop's carrying is unchanged by renaming at its place.** A carrying that goes with the knock, renamed by
knocks at a place it leaves and comes back to, is itself. -/
theorem a_loops_carrying_is_unchanged_by_renaming_at_its_place (C : Num4 → Num4)
    (hC : ∀ x, C (turnInPlace ⟨0, 1, 0, 0⟩ x) = turnInPlace ⟨0, 1, 0, 0⟩ (C x)) (a b m : ℕ) (hab : a + b = 4 * m)
    (x : Num4) :
    (turnInPlace ⟨0, 1, 0, 0⟩)^[a] (C ((turnInPlace ⟨0, 1, 0, 0⟩)^[b] x)) = C x := by
  rw [(a_carrying_that_goes_with_the_knock_renamed_by_knocks_at_its_ends_goes_with_it_again C hC a b).2, hab,
    Function.iterate_mul]
  have h4 : ∀ (k : ℕ) (y : Num4), ((turnInPlace ⟨0, 1, 0, 0⟩)^[4])^[k] y = y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply, the_knock_four_times_is_no_turn, ih]
  exact h4 m (C x)

/-- **7. On the first heading both sides go with the knock, and the two products differ unless the number's second
part is zero.** So the carrying alone does not fix the side of a link on the first heading. -/
theorem on_the_first_heading_both_sides_go_with_the_knock_and_differ_unless_the_second_part_is_zero (a b : ℤ) :
    (∀ x, qmul ⟨a, b, 0, 0⟩ (turnInPlace ⟨0, 1, 0, 0⟩ x) = turnInPlace ⟨0, 1, 0, 0⟩ (qmul ⟨a, b, 0, 0⟩ x)) ∧
      (∀ x, qmul (turnInPlace ⟨0, 1, 0, 0⟩ x) ⟨a, b, 0, 0⟩ = turnInPlace ⟨0, 1, 0, 0⟩ (qmul x ⟨a, b, 0, 0⟩)) ∧
      (qmul ⟨a, b, 0, 0⟩ ⟨0, 0, 1, 0⟩ = qmul ⟨0, 0, 1, 0⟩ ⟨a, b, 0, 0⟩ ↔ b = 0) := by
  refine ⟨(a_near_side_product_goes_with_the_knock_exactly_on_the_first_heading _).2 ⟨rfl, rfl⟩,
    fun x => a_far_side_product_goes_with_the_knock _ x, ?_⟩
  simp only [qmul, Num4.mk.injEq]
  constructor
  · rintro ⟨-, -, -, h⟩; linarith
  · rintro rfl; refine ⟨by ring, by ring, by ring, by ring⟩

end APFPaper5.TheGaugePrincipleFromTheCarrying
