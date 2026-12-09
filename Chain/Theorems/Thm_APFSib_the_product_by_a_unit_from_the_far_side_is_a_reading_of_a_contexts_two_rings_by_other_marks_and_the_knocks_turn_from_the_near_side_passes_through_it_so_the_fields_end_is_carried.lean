/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_product_by_a_unit_from_the_far_side_is_a_reading_of_a_contexts_two_rings_by_other_marks_and_the_knocks_turn_from_the_near_side_passes_through_it_so_the_fields_end_is_carried
title: The far side is a renaming. The product by a unit from the far side is a reading of a context's two
 rings by other marks; the knock's turn from the near side passes through every product from the far side,
 so the field's end is carried by any rewriting from the far side, place by place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 17:51 Pacific: "lets follow this thread to the
 end and connect in in to gauge if it fits". A direction; not a ruling. ON FILE AND FOUND BY THE LOOKS.
 The builder's ruling record of 21 November 08:14, read whole: it names the axis a corner turns about and
 no way round. His control of 20 November: keeping the weight does not pick a hand. His file of 20 November
 on a field on the hops: a product from the far side passes through both tables, and rewriting place by
 place by numbers of weight one, made up for on the hops, passes through every record of the rule with
 three directions. His file of November: a product from the far side keeps the two headings apart exactly
 when it is plain. His qmul_assoc. This seat's file of 3 December: read with the last part reversed, the
 common knock is the product by the unit from the far side; the turn in place by the grid's unit goes with
 the turn to the next axis, and the product by the unit from the far side does not. This seat's rows 421
 and 423 of today, and its two files of 17:26 and 17:46. Imported: row 421, the builder's row 415.
status: PROVED. Statements 1 to 3 and 5 are arithmetic on this seat's unit ways and the grid's numbers.
 Statement 4 is said of the family on the ring with every ring held. No definition is added.
statement: in words.
 1. The number of each unit way is one-and-the-unit times a number of weight one, and no two unit ways
    have one number.
 2. Reading the first ring one knock back and the second one knock on multiplies a tally's number by the
    first unit from the far side.
 3. Reading the two rings in the other order, with the ring that was first crossed, multiplies a tally's
    number by the second unit from the far side.
 4. The turn in place from the near side passes through every product from the far side. So where a field
    is in step with a field of families of held rings, the field's end holds of the field rewritten from
    the far side by any numbers, one at each place.
 5. Each of the two readings goes with the knock and with the reverse, and undoes itself after four turns
    or less.
note: What it shows. A product by a unit from the far side is one of the namings of a context's two rings
 (statements 2 and 3; the third unit is the two done one after the other). Such a naming goes with the
 knock and the reverse (statement 5), so by row 421, statements 14 and 15, no end sees it. And whatever is
 done from the far side, place by place, the knock's turn passes through it (statement 4): that is the
 product's associativity, which is the ruling of call 22 (composing along a way). So under the ends there
 are two kinds of renaming that pass through one another: quarter turns from the near side (row 423) and
 units from the far side. WHAT IT DOES NOT SHOW. That the grid's rule lets a rewriting from the far side
 through: on the rule with three directions that is the builder's file of 20 November, with a field on the
 hops; read part for part on the world of marks, the turn to the next axis does not go with the far side
 (this seat's file of 3 December). The join of those two readings is not typed. That there is a continuum
 of such renamings: these are the four quarter turns and the eight units. That any loop count is other
 than nought. That the gauge template is selected. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_labelling_of_the_outputs_is_unseen_by_the_ends_at_a_place_the_fields_end_sees_only_the_sense_of_the_turn_and_the_sense_goes_with_which_of_the_grids_two_units_is_the_unit
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheFarSideIsARenaming

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. The number of each unit way is one-and-the-unit times a number of weight one, and no two unit ways
have one number.** -/
theorem the_number_of_each_unit_way_is_one_and_the_unit_times_a_number_of_weight_one_and_no_two_unit_ways_have_one_number :
    (∀ w : UWay, ∃ u : Num4, weight u = 1 ∧ numU w = qmul ⟨1, 1, 0, 0⟩ u) ∧ Function.Injective numU := by
  constructor
  · rintro ⟨h, a, b⟩
    cases h <;> cases a <;> cases b
    · exact ⟨⟨0, 0, 1, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨0, 0, 0, -1⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨0, 0, 0, 1⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨0, 0, -1, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨1, 0, 0, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨0, -1, 0, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨0, 1, 0, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
    · exact ⟨⟨-1, 0, 0, 0⟩, by simp [weight], by ext <;> simp [numU, signZ, qmul]⟩
  · rintro ⟨h, a, b⟩ ⟨h', a', b'⟩ e
    have er := congrArg Num4.r e
    have ex := congrArg Num4.x e
    have ey := congrArg Num4.y e
    have ez := congrArg Num4.z e
    cases h <;> cases a <;> cases b <;> cases h' <;> cases a' <;> cases b' <;>
      simp [numU, signZ] at er ex ey ez <;> rfl

/-- **2. Reading the first ring one knock back and the second one knock on multiplies a tally's number by the
first unit from the far side.** -/
theorem reading_the_first_ring_one_knock_back_and_the_second_one_knock_on_multiplies_a_tallys_number_by_the_first_unit_from_the_far_side
    (T : Tally) :
    numT (fun v => T (v.1, xor v.2.2 (!v.1), xor v.2.1 v.1)) = qmul (numT T) ⟨0, 1, 0, 0⟩ := by
  ext <;> simp only [numT_r, numT_x, numT_y, numT_z, qmul, Bool.not_false, Bool.not_true, Bool.xor_false,
    Bool.xor_true] <;> ring

/-- **3. Reading the two rings in the other order, with the ring that was first crossed, multiplies a
tally's number by the second unit from the far side.** -/
theorem reading_the_two_rings_in_the_other_order_with_the_ring_that_was_first_crossed_multiplies_a_tallys_number_by_the_second_unit_from_the_far_side
    (T : Tally) :
    numT (fun v => T (!v.1, xor v.2.1 v.1, xor v.2.2 v.1)) = qmul (numT T) ⟨0, 0, 1, 0⟩ := by
  ext <;> simp only [numT_r, numT_x, numT_y, numT_z, qmul, Bool.not_false, Bool.not_true, Bool.xor_false,
    Bool.xor_true] <;> ring

/-- **4. The turn in place from the near side passes through every product from the far side; so the
field's end holds of a field rewritten from the far side by any numbers, one at each place.** -/
theorem the_turn_in_place_from_the_near_side_passes_through_every_product_from_the_far_side_so_the_fields_end_holds_of_a_field_rewritten_from_the_far_side_place_by_place
    (F : V3 → Num4) (FF : FamilyField) (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2)
    (hF : ∀ p, F p = numT (tallyOf (FF p))) (G : V3 → Num4) :
    (∀ u q v : Num4, turnInPlace u (qmul q v) = qmul (turnInPlace u q) v) ∧
      ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ (qmul (F p) (G p)) =
        qmul (numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2)))) (G p) := by
  have pass : ∀ u q v : Num4, turnInPlace u (qmul q v) = qmul (turnInPlace u q) v := by
    intro u q v
    ext <;> simp only [turnInPlace, qmul] <;> ring
  refine ⟨pass, fun p => ?_⟩
  rw [pass,
    APFOne.TheFamilyOnTheRing.the_fields_end_on_the_ring_a_field_in_step_with_a_field_of_families_stays_in_step_when_the_grid_turns_and_every_ring_is_knocked
      F FF hs hF p]

/-- **5. Each of the two readings goes with the knock and with the reverse, and undoes itself after four
turns or less.** -/
theorem each_of_the_two_readings_goes_with_the_knock_and_with_the_reverse_and_comes_back_after_four
    (s t : UWay → UWay) (hs : s = fun v => (v.1, xor v.2.2 (!v.1), xor v.2.1 v.1))
    (ht : t = fun v => (!v.1, xor v.2.1 v.1, xor v.2.2 v.1)) :
    (∀ w, s (knockU w) = knockU (s w)) ∧ (∀ w, s (oppU w) = oppU (s w)) ∧
      (∀ w, t (knockU w) = knockU (t w)) ∧ (∀ w, t (oppU w) = oppU (t w)) ∧
      (∀ w, s (s (s (s w))) = w) ∧ (∀ w, t (t (t (t w))) = w) ∧ (∀ w, t (t w) = oppU w) ∧
      (∀ w, s (s w) = oppU w) := by
  subst hs
  subst ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;> rfl

end APFSib.TheFarSideIsARenaming
