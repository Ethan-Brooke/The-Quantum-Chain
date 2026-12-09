/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_two_conventions_are_namings_at_the_ends_the_sense_goes_with_a_renaming_that_keeps_the_product_and_the_hand_with_one_ring_read_against_the_other_and_the_order_of_the_factors
title: The two conventions are namings at the ends. The sense of the turn goes with a renaming that keeps the
 grid's product; the hand goes with one ring read against the other, and with the order of the factors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 17:08 Pacific: "proceed", to this seat's Next
 line: take the two conventions the builder offered, the sense of the turn and the hand, and see whether each
 can be shown unseen or must be named as a convention. A direction; not a ruling. The builder's BASIS versions
 15 and 16, which name the two. On file and built on: this seat's row 421 of today (the labelling; its
 statements 6, 11 and 18 are used, and 13 to 17, 19 and 20 are cited); the builder's row 417 (the grid's
 product forced; statements 1 and 2 are used, and 4 is cited); his row 415 (the family ends on the ring;
 statements 7 and 8 are used); his definition of 19 November of the mirror of the last part (mirrorZ). On file and read, not imported: this seat's file of 3 December (the mirror
 of the last part is the mirror of one arm, and through it the common knock is the common knock on one arm
 and its reverse on the other), said there of supplied tables; the builder's file of 21 November (senses
 known one against another are known but for turning every one over); his file of 19 November (the place
 with marks picks no hand), said of the old world of marks.
status: PROVED. Statements 1 and 5 to 8 are said of the family on the ring, with every ring held where a
 statement asks it. Statements 2 to 4 are arithmetic on the grid's numbers. No definition is added.
statement: in words.
 1. The sense. The field's end read with every second output turned over is the field's end of record said
    of the field with its second and fourth parts turned over: in step exactly when in step, and the end
    exactly when the end.
 2. The mirror of the last part takes the grid's product to the product with its factors in the other
    order. It keeps one and the first two units, takes the third unit to its reverse, and undoes itself.
 3. The hand. A product with the laws of row 417, and the third unit the reverse of the product of the
    first two, is the quaternion product with its factors in the other order.
 4. So, read part by part, such a product of the grid's numbers is the grid's product with its factors in
    the other order.
 5. On the ring: reading the second ring's second output turned over, and the first ring's as of record,
    does to a tally's number what the mirror of the last part does.
 6. Read that way, the knock is the knock on the first heading and the knock the other way round on the
    second; the reverse is the reverse; and the reading undoes itself.
 7. The field's end read that way holds with the unit from the far side, and it is the field's end of
    record said of the mirrored field: in step exactly when in step, and the end exactly when the end.
 8. The end at a place read that way: two families of one number as read are one object by B01, where each
    record is a count by a table kept by the knock as read and turned over by the reverse.
note: What it shows. Each convention is turned over by a renaming that carries the chain's ends to
 themselves. The sense: by statement 1 with row 421 (statement 18: the renaming keeps the grid's product
 and takes the unit to its minus; statements 13 and 14: the ends at a place; statement 19: the knock is a
 hold). The hand: by statements 2 to 8, with row 421's statement 13 for the one-tally end, which is said
 there of any rearrangement, and its statement 19 for the knock as a hold in either sense. The other hand's product is the same product with its factors
 written in the other order (3, 4); and with the order of writing kept, the other hand is what the field's
 end reads when one ring's second output is read turned over and the other's is not (5 to 7). So at the six
 ends neither is a fact. Each is a naming. With the names fixed the two sides of each do differ: row 421,
 statements 17 and 20, and row 417, statement 4, are the controls, and they are not repeated here. WHAT IT
 DOES NOT SHOW. That the grid's rule, its links or its loop counts are carried to themselves by either
 renaming: the walk under the ends does not reach them, and nothing of them is typed here. That nothing
 anywhere picks a hand. That the two rings of a context must be read alike: among the sixteen readings that
 do read them alike, the knock turns both headings the same way round, so none gives the turn from the far
 side (read off row 421, statements 15 and 16, with row 417, statement 4; not typed as one statement). The
 grid's end is not restated: it names no unit and no product. The tally-to-number end is not restated: it
 has no hypothesis and holds in any reading. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_labelling_of_the_outputs_is_unseen_by_the_ends_at_a_place_the_fields_end_sees_only_the_sense_of_the_turn_and_the_sense_goes_with_which_of_the_grids_two_units_is_the_unit
import Theorems.Thm_APFPaper6_the_grids_product_is_forced_by_adding_where_ways_meet_composing_along_a_way_and_quarter_turn_axes_and_the_turn_in_place_is_from_the_near_side
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheTwoConventions

open APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. The sense. The field's end read with every second output turned over is the field's end of record
said of the field with its second and fourth parts turned over.** -/
theorem the_fields_end_read_in_the_other_sense_is_the_fields_end_of_record_said_of_the_field_with_its_second_and_fourth_parts_turned_over
    (F : V3 → Num4) (FF : FamilyField) :
    ((∀ p, F p = numT fun v => tallyOf (FF p) (v.1, v.2.1, !v.2.2)) ↔
        ∀ p, (⟨(F p).r, -(F p).x, (F p).y, -(F p).z⟩ : Num4) = numT (tallyOf (FF p))) ∧
      ((∀ p, turnInPlace ⟨0, -1, 0, 0⟩ (F p) =
          numT fun v => tallyOf ((FF p).map fun c => (knock c.1, knock c.2)) (v.1, v.2.1, !v.2.2)) ↔
        ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ ⟨(F p).r, -(F p).x, (F p).y, -(F p).z⟩ =
          numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2)))) := by
  have tw : ∀ T : Tally, numT (fun v => T (v.1, v.2.1, !v.2.2)) =
      ⟨(numT T).r, -(numT T).x, (numT T).y, -(numT T).z⟩ :=
    APFSib.TheLabelling.turning_the_second_and_fourth_parts_of_every_number_over_keeps_the_grids_product_and_its_one_takes_the_unit_to_its_minus_and_is_what_turning_every_second_output_over_does_to_a_tallys_number.2.2
  have key : ∀ (q : Num4) (T : Tally),
      q = numT (fun v => T (v.1, v.2.1, !v.2.2)) ↔ (⟨q.r, -q.x, q.y, -q.z⟩ : Num4) = numT T := by
    intro q T
    rw [tw T]
    constructor
    · intro h
      rw [h]
      ext <;> simp
    · intro h
      rw [← h]
      ext <;> simp
  have turn : ∀ q : Num4, (⟨(turnInPlace ⟨0, -1, 0, 0⟩ q).r, -(turnInPlace ⟨0, -1, 0, 0⟩ q).x,
      (turnInPlace ⟨0, -1, 0, 0⟩ q).y, -(turnInPlace ⟨0, -1, 0, 0⟩ q).z⟩ : Num4) =
      turnInPlace ⟨0, 1, 0, 0⟩ ⟨q.r, -q.x, q.y, -q.z⟩ := by
    intro q
    ext <;> simp only [turnInPlace, qmul] <;> ring
  refine ⟨forall_congr' fun p => key (F p) (tallyOf (FF p)), forall_congr' fun p => ?_⟩
  exact (key (turnInPlace ⟨0, -1, 0, 0⟩ (F p))
    (tallyOf ((FF p).map fun c => (knock c.1, knock c.2)))).trans (by rw [turn (F p)])

/-- **2. The mirror of the last part takes the grid's product to the product with its factors in the other
order. It keeps one and the first two units, takes the third unit to its reverse, and undoes itself.** -/
theorem the_mirror_of_the_last_part_takes_the_grids_product_to_the_product_with_its_factors_in_the_other_order_keeps_one_and_the_first_two_units_and_takes_the_third_to_its_reverse :
    (∀ a b : Num4, mirrorZ (qmul a b) = qmul (mirrorZ b) (mirrorZ a)) ∧
      (∀ a : Num4, mirrorZ (mirrorZ a) = a) ∧
      mirrorZ ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ ∧ mirrorZ ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ ∧
      mirrorZ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ ∧ mirrorZ ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, -1⟩ ∧
      qmul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ ∧ qmul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, -1⟩ := by
  refine ⟨fun a b => ?_, fun a => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp only [mirrorZ, qmul] <;> ring
  · ext <;> simp [mirrorZ]
  all_goals (ext <;> simp [mirrorZ, qmul])

/-- **3. The hand. A product with the laws of row 417, and the third unit the reverse of the product of the
first two, is the quaternion product with its factors in the other order.** -/
theorem a_product_with_the_laws_named_and_the_third_unit_the_reverse_of_the_product_of_the_first_two_is_the_quaternion_product_with_its_factors_in_the_other_order
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (hii : m ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = -1) (hjj : m ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = -1)
    (hij : m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = -⟨0, 0, 0, 1⟩) (hkk : m ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ = -1) :
    ∀ a b, m a b = b * a := by
  let L : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun b => AddMonoidHom.mk' (fun a => m a b) (fun a a' => hl a a' b)
  let Rr : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun a => AddMonoidHom.mk' (fun b => m a b) (fun b b' => hr a b b')
  have nl : ∀ a b, m (-a) b = -(m a b) := fun a b => (L b).map_neg a
  have nr : ∀ a b, m a (-b) = -(m a b) := fun a b => (Rr a).map_neg b
  have e1 : m ⟨0, 1, 0, 0⟩ (m (m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩) = -1 := by
    rw [has ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩,
      ← has ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ (m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩), hij, nl, nr, hkk, neg_neg]
  have e2 : m (m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩ = ⟨0, 1, 0, 0⟩ := by
    have e : m ⟨0, 1, 0, 0⟩ (m ⟨0, 1, 0, 0⟩ (m (m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩)) =
        m ⟨0, 1, 0, 0⟩ (-1) := by rw [e1]
    rw [← has ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩, hii, nl, h1l, nr, h1r] at e
    exact neg_injective e
  have e3 : m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
    have e : m (m (m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩ =
        m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ := by rw [e2]
    rw [has (m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩, hjj, nr, h1r, hij] at e
    exact neg_injective e
  have key :=
    APFPaper6.TheGridsProductForced.a_product_that_adds_where_ways_meet_composes_along_a_way_has_one_as_the_number_of_no_turn_and_quarter_turn_axes_with_the_third_the_product_of_the_first_two_is_the_quaternion_product
      (fun a b => m b a) (fun a b c => hr c a b) (fun a b c => hl b c a) (fun a b c => (has c b a).symm)
      h1r h1l hii hjj e3 hkk
  intro a b
  exact key b a

/-- **4. So, read part by part, such a product of the grid's numbers is the grid's product with its factors
in the other order.** -/
theorem so_read_part_by_part_such_a_product_of_the_grids_numbers_is_the_grids_product_with_its_factors_in_the_other_order
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (hii : m ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = -1) (hjj : m ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = -1)
    (hij : m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = -⟨0, 0, 0, 1⟩) (hkk : m ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ = -1)
    (p q : Num4) :
    m ⟨p.r, p.x, p.y, p.z⟩ ⟨q.r, q.x, q.y, q.z⟩ =
      ⟨(qmul q p).r, (qmul q p).x, (qmul q p).y, (qmul q p).z⟩ := by
  rw [a_product_with_the_laws_named_and_the_third_unit_the_reverse_of_the_product_of_the_first_two_is_the_quaternion_product_with_its_factors_in_the_other_order
    m hl hr has h1l h1r hii hjj hij hkk]
  exact (APFPaper6.TheGridsProductForced.the_grids_product_of_two_numbers_read_part_by_part_is_the_quaternion_product
    q p).symm

/-- **5. On the ring: reading the second ring's second output turned over, and the first ring's as of record,
does to a tally's number what the mirror of the last part does.** -/
theorem reading_the_second_rings_second_output_turned_over_does_to_a_tallys_number_what_the_mirror_of_the_last_part_does
    (T : Tally) : numT (fun v => T (v.1, v.2.1, xor v.2.2 (!v.1))) = mirrorZ (numT T) := by
  ext <;> simp only [numT_r, numT_x, numT_y, numT_z, mirrorZ, Bool.not_false, Bool.not_true, Bool.xor_false,
    Bool.xor_true] <;> ring

/-- **6. Read that way, the knock is the knock on the first heading and the knock the other way round on the
second; the reverse is the reverse; and the reading undoes itself.** -/
theorem read_with_the_second_rings_second_output_turned_over_the_knock_is_the_knock_on_the_first_heading_and_the_knock_the_other_way_round_on_the_second_and_the_reverse_is_the_reverse
    (tw : UWay → UWay) (htw : tw = fun v => (v.1, v.2.1, xor v.2.2 (!v.1))) :
    (∀ v, tw (tw v) = v) ∧
      (∀ v, tw (knockU (tw v)) = if v.1 then knockU v else knockU (knockU (knockU v))) ∧
      (∀ v, tw (oppU (tw v)) = oppU v) := by
  subst htw
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;> rfl

/-- **7. The field's end read that way holds with the unit from the far side, and it is the field's end of
record said of the mirrored field.** -/
theorem the_fields_end_read_with_the_second_rings_second_output_turned_over_holds_with_the_unit_from_the_far_side_and_is_the_end_of_record_said_of_the_mirrored_field
    (F : V3 → Num4) (FF : FamilyField) (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) :
    ((∀ p, F p = numT fun v => tallyOf (FF p) (v.1, v.2.1, xor v.2.2 (!v.1))) ↔
        ∀ p, mirrorZ (F p) = numT (tallyOf (FF p))) ∧
      ((∀ p, qmul (F p) ⟨0, 1, 0, 0⟩ =
          numT fun v => tallyOf ((FF p).map fun c => (knock c.1, knock c.2))
            (v.1, v.2.1, xor v.2.2 (!v.1))) ↔
        ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ (F p)) =
          numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2)))) ∧
      ((∀ p, F p = numT fun v => tallyOf (FF p) (v.1, v.2.1, xor v.2.2 (!v.1))) →
        ∀ p, qmul (F p) ⟨0, 1, 0, 0⟩ =
          numT fun v => tallyOf ((FF p).map fun c => (knock c.1, knock c.2))
            (v.1, v.2.1, xor v.2.2 (!v.1))) := by
  have inv : ∀ a : Num4, mirrorZ (mirrorZ a) = a := fun a => by ext <;> simp [mirrorZ]
  have key : ∀ (q : Num4) (T : Tally),
      q = numT (fun v => T (v.1, v.2.1, xor v.2.2 (!v.1))) ↔ mirrorZ q = numT T := by
    intro q T
    rw [reading_the_second_rings_second_output_turned_over_does_to_a_tallys_number_what_the_mirror_of_the_last_part_does T]
    constructor
    · intro h
      rw [h, inv]
    · intro h
      rw [← h, inv]
  have far : ∀ q : Num4, mirrorZ (qmul q ⟨0, 1, 0, 0⟩) = turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ q) := by
    intro q
    ext <;> simp only [mirrorZ, turnInPlace, qmul] <;> ring
  have e1 : ∀ p, F p = numT (fun v => tallyOf (FF p) (v.1, v.2.1, xor v.2.2 (!v.1))) ↔
      mirrorZ (F p) = numT (tallyOf (FF p)) := fun p => key (F p) (tallyOf (FF p))
  have e2 : ∀ p, qmul (F p) ⟨0, 1, 0, 0⟩ =
        numT (fun v => tallyOf ((FF p).map fun c => (knock c.1, knock c.2)) (v.1, v.2.1, xor v.2.2 (!v.1))) ↔
      turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ (F p)) =
        numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2))) := fun p =>
    (key (qmul (F p) ⟨0, 1, 0, 0⟩) (tallyOf ((FF p).map fun c => (knock c.1, knock c.2)))).trans
      (by rw [far (F p)])
  refine ⟨forall_congr' e1, forall_congr' e2, fun h p => ?_⟩
  exact (e2 p).2
    (APFOne.TheFamilyOnTheRing.the_fields_end_on_the_ring_a_field_in_step_with_a_field_of_families_stays_in_step_when_the_grid_turns_and_every_ring_is_knocked
      (fun p => mirrorZ (F p)) FF hs (fun p => (e1 p).1 (h p)) p)

/-- **8. The end at a place read that way: two families of one number as read are one object by B01, where
each record is a count by a table kept by the knock as read and turned over by the reverse.** -/
theorem the_end_at_a_place_read_with_the_second_rings_second_output_turned_over_two_families_of_one_number_as_read_are_one_object_by_B01
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (tw : UWay → UWay) (htw : tw = fun v => (v.1, v.2.1, xor v.2.2 (!v.1)))
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ v v', P (tw (knockU (tw v))) (tw (knockU (tw v'))) = P v v') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (∑ v, ∑ v', tallyOf fam (tw v) * P v v' * m v')
        (∑ v, ∑ v', tallyOf fam (tw v) * P v v' * tallyOf fam (tw v')))
    (fam fam' : Family)
    (h : numT (fun v => tallyOf fam (tw v)) = numT (fun v => tallyOf fam' (tw v))) :
    obj fam = obj fam' := by
  have inv : ∀ w, tw (tw w) = w := by
    rw [htw]
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  have hopp : ∀ w, tw (oppU w) = oppU (tw w) := by
    rw [htw]
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  refine APFOne.TheFamilyOnTheRing.the_end_at_a_place_on_the_ring_two_families_of_one_number_are_one_object_by_B01
    obj ρ hB01 (fun k => ?_) fam fam' ?_
  · obtain ⟨P, m, g, hkn, hop, hr⟩ := hcounts k
    refine ⟨fun w w' => P (tw w) (tw w'), fun w => m (tw w), g, ?_, ?_, ?_⟩
    · intro w w'
      have e := hkn (tw w) (tw w')
      simp only [inv] at e
      exact e
    · intro w w'
      show P (tw (oppU w)) (tw w') = -P (tw w) (tw w')
      rw [hopp]
      exact hop _ _
    · intro fam₀
      obtain ⟨c1, c2⟩ :=
        APFSib.TheLabelling.the_counts_of_a_family_read_through_a_rearrangement_are_its_counts_by_the_table_and_the_tally_carried_back
          tw tw inv inv P m fam₀
      rw [hr fam₀, c1, c2]
  · exact (APFSib.TheLabelling.two_tallies_read_through_a_rearrangement_that_goes_with_the_reverse_have_one_number_exactly_when_they_have_one_number
      tw tw inv hopp _ _).1 h

end APFSib.TheTwoConventions
