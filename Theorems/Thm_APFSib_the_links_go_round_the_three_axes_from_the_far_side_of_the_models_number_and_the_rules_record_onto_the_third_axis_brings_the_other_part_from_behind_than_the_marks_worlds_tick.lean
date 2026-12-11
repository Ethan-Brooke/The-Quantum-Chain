/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_links_go_round_the_three_axes_from_the_far_side_of_the_models_number_and_the_rules_record_onto_the_third_axis_brings_the_other_part_from_behind_than_the_marks_worlds_tick
title: The links carried round. In the builder's model of 20 November a field laid on any of the three axes,
 through one record with a field on the hops, is a field laid on the next axis, each hop's number
 multiplying the model's number from the far side; so it is round a whole round. And in the coordinates of
 the world of marks the rule's record onto the third axis brings the last two parts from behind, where the
 tick of the world of marks brings the first two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 19:14 Pacific: "carry the links", to this seat's
 Next line: carry the links statement round the third axis and back to the first. A direction; not a
 ruling. ON FILE AND FOUND BY READING, each imported and not changed. The builder's model of 20 November: a
 number at every place laid on an axis, by the unit of the axis from the near side and minus the first
 unit from the far side; its record; and his three statements that one record of the rule onto the next
 axis takes a field laid on the first, second or third axis to a field laid on the next. His statement
 there that his model's laying on the first axis is his laying of 19 November of twice the number with its
 last part turned over. His record with a field on the hops (20 November). The tick of the world of marks
 (19 November), of which his statement on file is for the record onto the second axis; that the three
 turns act alike is, by his own header, supplied. The tree was searched for the tick onto the third or the
 first axis set against the rule's record or the model's laying; no file has it.
status: PROVED, of SUPPLIED data: the builder's rule with three directions, his model's laying and record,
 his record with a field on the hops, and the tick of the world of marks. Arithmetic. No definition is
 added.
statement: in words. A hop's number is said here to be on its first two parts.
 1. On a pattern laid on any axis in the model's laying, the product from the far side by a number on its
    first two parts is the laying of the model's number times that number from the far side.
 2. One record with a field on the hops, on a field laid on the first axis, is a field laid on the second:
    its number is the forward part of the number one hop back, times that hop's number from the far side,
    and the backward part of the number one hop on, times that hop's number.
 3. The same from the second axis onto the third.
 4. The same from the third axis onto the first.
 5. So through three records with fields on the hops, a field laid on the first axis is a field laid on the
    first axis again: a number at every place stays one round the whole round.
 6. In the coordinates of the world of marks, on a field laid on the second axis as the builder's
    statement of 19 November lays it, the rule's record onto the third axis is the tick onto the third axis
    of the field with its last two parts turned over.
 7. So at each place that record puts on the heading with the third axis the last two parts of the turned
    number one hop back, and on the heading against it the first two parts of the turned number one hop
    on; the tick of the world of marks reads the first two from behind and the last two from ahead.
 8. Control. Two fields whose ticks onto the third axis are the same at a place have records of the rule
    that differ there. So no laying on the third axis makes the tick of the world of marks the rule's
    record.
note: What it shows. In the model's number the links go round all three axes, from the far side, and a
 number on its first two parts keeps the field laid on every axis (1 to 5). The world of marks is the rule
 on its first record, by the builder's statement of 19 November; on its second it is not (6 to 8): its
 tick brings the other part from behind. So this seat's statement of 19:09 today, that its tick through
 links is the builder's record with a field on the hops, is of the record onto the second axis and does
 not carry round as it stands; in the model's number it does. WHAT IT DOES NOT SHOW. Anything for a hop
 number with a third or fourth part. That the world of marks is wrong: it is a supplied world, and that
 its three turns act alike is supplied. What the tick of the world of marks onto the first axis is against
 the rule. That a link's number is forced to multiply from this side. That any of this is under the ends
 of the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_AFieldOnTheHops
import Definitions.Def_APFPaper6_TheModelLaidOnTheHeadings
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheLinksRoundTheAxes

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

/-- **1. On a pattern laid on any axis in the model's laying, the product from the far side by a number on
its first two parts is the laying of the model's number times that number from the far side.** -/
theorem on_a_pattern_laid_on_any_axis_the_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_laying_of_the_models_number_times_it_from_the_far_side
    (a : ℕ) (q : Num4) (s t : ℤ) :
    h6rmul (laidOn a q) ⟨s, t, 0, 0⟩ = laidOn a (qmul q ⟨s, t, 0, 0⟩) := by
  rcases a with _ | _ | n <;>
    ext <;> simp only [h6rmul, laidOn, numPlus, numMinus, sideOf, axisUnit, qmul] <;> ring

/-- **2. One record with a field on the hops, on a field laid on the first axis, is a field laid on the
second.** -/
theorem one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_first_axis_to_one_laid_on_the_second_each_hops_number_from_the_far_side
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (Q : V3 → Num4) (x : V3) :
    fieldStepG tableStep3N g (laidOnAll 0 Q) x =
      laidOn 1
        (numPlus
          (qmul (numPlus (Q (hopBack 1 x)) (sideOf 1 (Q (hopBack 1 x)))) (g (hopBack 1 x) .py))
          (qmul (numMinus (Q (hopOn 1 x)) (sideOf 1 (Q (hopOn 1 x)))) (g (hopOn 1 x) .my))) := by
  obtain ⟨hy1, hz1⟩ := hg ⟨x.x, x.y - 1, x.z⟩ .py
  obtain ⟨hy2, hz2⟩ := hg ⟨x.x, x.y + 1, x.z⟩ .my
  ext <;>
    simp only [fieldStepG, tableStep3N, laidOnAll, laidOn, hopBack, hopOn, numPlus, numMinus,
      sideOf, axisUnit, qmul, nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **3. The same from the second axis onto the third.** -/
theorem one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_second_axis_to_one_laid_on_the_third_each_hops_number_from_the_far_side
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (Q : V3 → Num4) (x : V3) :
    fieldStepG tableStep3N g (laidOnAll 1 Q) x =
      laidOn 2
        (numPlus
          (qmul (numPlus (Q (hopBack 2 x)) (sideOf 2 (Q (hopBack 2 x)))) (g (hopBack 2 x) .pz))
          (qmul (numMinus (Q (hopOn 2 x)) (sideOf 2 (Q (hopOn 2 x)))) (g (hopOn 2 x) .mz))) := by
  obtain ⟨hy1, hz1⟩ := hg ⟨x.x, x.y, x.z - 1⟩ .pz
  obtain ⟨hy2, hz2⟩ := hg ⟨x.x, x.y, x.z + 1⟩ .mz
  ext <;>
    simp only [fieldStepG, tableStep3N, laidOnAll, laidOn, hopBack, hopOn, numPlus, numMinus,
      sideOf, axisUnit, qmul, nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **4. The same from the third axis onto the first.** -/
theorem one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_third_axis_to_one_laid_on_the_first_each_hops_number_from_the_far_side
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (Q : V3 → Num4) (x : V3) :
    fieldStepG tableStep3N g (laidOnAll 2 Q) x =
      laidOn 0
        (numPlus
          (qmul (numPlus (Q (hopBack 0 x)) (sideOf 0 (Q (hopBack 0 x)))) (g (hopBack 0 x) .px))
          (qmul (numMinus (Q (hopOn 0 x)) (sideOf 0 (Q (hopOn 0 x)))) (g (hopOn 0 x) .mx))) := by
  obtain ⟨hy1, hz1⟩ := hg ⟨x.x - 1, x.y, x.z⟩ .px
  obtain ⟨hy2, hz2⟩ := hg ⟨x.x + 1, x.y, x.z⟩ .mx
  ext <;>
    simp only [fieldStepG, tableStep3N, laidOnAll, laidOn, hopBack, hopOn, numPlus, numMinus,
      sideOf, axisUnit, qmul, nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **5. So through three records with fields on the hops, a field laid on the first axis is a field laid
on the first axis again.** -/
theorem through_three_records_with_fields_on_the_hops_a_field_laid_on_the_first_axis_is_a_field_laid_on_the_first_axis_again
    (g1 g2 g3 : V3 → Heading → Num4)
    (h1 : ∀ (x : V3) (h : Heading), (g1 x h).y = 0 ∧ (g1 x h).z = 0)
    (h2 : ∀ (x : V3) (h : Heading), (g2 x h).y = 0 ∧ (g2 x h).z = 0)
    (h3 : ∀ (x : V3) (h : Heading), (g3 x h).y = 0 ∧ (g3 x h).z = 0)
    (Q : V3 → Num4) :
    ∃ Q' : V3 → Num4,
      fieldStepG tableStep3N g3
          (fieldStepG tableStep3N g2 (fieldStepG tableStep3N g1 (laidOnAll 0 Q))) =
        laidOnAll 0 Q' := by
  have e1 : fieldStepG tableStep3N g1 (laidOnAll 0 Q) = laidOnAll 1 (fun x =>
      numPlus
        (qmul (numPlus (Q (hopBack 1 x)) (sideOf 1 (Q (hopBack 1 x)))) (g1 (hopBack 1 x) .py))
        (qmul (numMinus (Q (hopOn 1 x)) (sideOf 1 (Q (hopOn 1 x)))) (g1 (hopOn 1 x) .my))) :=
    funext fun x =>
      one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_first_axis_to_one_laid_on_the_second_each_hops_number_from_the_far_side
        g1 h1 Q x
  rw [e1]
  have e2 := fun (Q1 : V3 → Num4) => (funext fun x =>
      one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_second_axis_to_one_laid_on_the_third_each_hops_number_from_the_far_side
        g2 h2 Q1 x : fieldStepG tableStep3N g2 (laidOnAll 1 Q1) = laidOnAll 2 (fun x =>
      numPlus
        (qmul (numPlus (Q1 (hopBack 2 x)) (sideOf 2 (Q1 (hopBack 2 x)))) (g2 (hopBack 2 x) .pz))
        (qmul (numMinus (Q1 (hopOn 2 x)) (sideOf 2 (Q1 (hopOn 2 x)))) (g2 (hopOn 2 x) .mz))))
  rw [e2]
  exact ⟨_, funext fun x =>
    one_record_with_a_field_on_the_hops_takes_a_field_laid_on_the_third_axis_to_one_laid_on_the_first_each_hops_number_from_the_far_side
      g3 h3 _ x⟩

/-- **6. In the coordinates of the world of marks, the rule's record onto the third axis is the tick onto
the third axis of the field with its last two parts turned over.** -/
theorem in_the_coordinates_of_the_world_of_marks_the_rules_record_onto_the_third_axis_is_the_tick_of_the_field_with_its_last_two_parts_turned_over
    (N : V3 → Num4) (p : V3) (S : Num4)
    (hS : S = tickField 2 (fun p' => ⟨(N p').r, (N p').x, -(N p').y, -(N p').z⟩) p) :
    fieldStep3N
        (fun p' => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨(N p').r, (N p').x, (N p').x, (N p').r⟩,
          ⟨(N p').y, (N p').z, -(N p').z, -(N p').y⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) p =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
        ⟨S.r - S.x, S.r + S.x, S.x - S.r, S.r + S.x⟩,
        ⟨S.y + S.z, S.z - S.y, S.y + S.z, S.y - S.z⟩⟩ := by
  subst hS
  have hb : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl
  have ha : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
  ext <;> simp only [fieldStep3N, tableStep3N, tickField, relay, hb, ha, qmul, nadd] <;> ring

/-- **7. So that record puts on the heading with the third axis the last two parts of the turned number
one hop back, and on the heading against it the first two parts of the turned number one hop on; the tick
of the world of marks reads the first two from behind and the last two from ahead.** -/
theorem the_rules_record_onto_the_third_axis_brings_the_last_two_parts_of_the_turned_number_from_behind_where_the_tick_of_the_world_of_marks_brings_the_first_two
    (N : V3 → Num4) (p : V3) (B A : Num4) (hB : B = relay (N (behind 2 p)))
    (hA : A = relay (N (ahead 2 p))) :
    ((fieldStep3N
        (fun p' => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨(N p').r, (N p').x, (N p').x, (N p').r⟩,
          ⟨(N p').y, (N p').z, -(N p').z, -(N p').y⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) p).pz =
        ⟨B.y - B.z, B.y + B.z, B.z - B.y, B.y + B.z⟩ ∧
      (fieldStep3N
        (fun p' => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨(N p').r, (N p').x, (N p').x, (N p').r⟩,
          ⟨(N p').y, (N p').z, -(N p').z, -(N p').y⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) p).mz =
        ⟨A.r + A.x, A.x - A.r, A.r + A.x, A.r - A.x⟩) ∧
      tickField 2 N p = ⟨B.r, B.x, A.y, A.z⟩ := by
  subst hB
  subst hA
  have hb : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl
  have ha : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · ext <;> simp only [fieldStep3N, tableStep3N, relay, hb, qmul, nadd] <;> ring
  · ext <;> simp only [fieldStep3N, tableStep3N, relay, ha, qmul, nadd] <;> ring

/-- **8. Control. Two fields whose ticks onto the third axis are the same at a place have records of the
rule that differ there.** -/
theorem two_fields_with_the_same_tick_onto_the_third_axis_at_a_place_have_records_of_the_rule_that_differ_there
    (c : V3) :
    tickField 2 (onlyAt c ⟨1, 0, 0, 0⟩) (ahead 2 c) = tickField 2 (onlyAt c ⟨0, 0, 0, -1⟩) (ahead 2 c) ∧
      fieldStep3N
          (fun p' => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
            ⟨(onlyAt c ⟨1, 0, 0, 0⟩ p').r, (onlyAt c ⟨1, 0, 0, 0⟩ p').x, (onlyAt c ⟨1, 0, 0, 0⟩ p').x,
              (onlyAt c ⟨1, 0, 0, 0⟩ p').r⟩,
            ⟨(onlyAt c ⟨1, 0, 0, 0⟩ p').y, (onlyAt c ⟨1, 0, 0, 0⟩ p').z, -(onlyAt c ⟨1, 0, 0, 0⟩ p').z,
              -(onlyAt c ⟨1, 0, 0, 0⟩ p').y⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) (ahead 2 c) ≠
        fieldStep3N
          (fun p' => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
            ⟨(onlyAt c ⟨0, 0, 0, -1⟩ p').r, (onlyAt c ⟨0, 0, 0, -1⟩ p').x,
              (onlyAt c ⟨0, 0, 0, -1⟩ p').x, (onlyAt c ⟨0, 0, 0, -1⟩ p').r⟩,
            ⟨(onlyAt c ⟨0, 0, 0, -1⟩ p').y, (onlyAt c ⟨0, 0, 0, -1⟩ p').z,
              -(onlyAt c ⟨0, 0, 0, -1⟩ p').z, -(onlyAt c ⟨0, 0, 0, -1⟩ p').y⟩, ⟨0, 0, 0, 0⟩,
            ⟨0, 0, 0, 0⟩⟩) (ahead 2 c) := by
  have hbk : behind 2 (ahead 2 c) = c := the_place_behind_the_place_ahead 2 c
  have hah : ahead 2 (ahead 2 c) ≠ c := a_place_is_not_two_ahead_of_itself 2 c
  have t1 := (the_rules_record_onto_the_third_axis_brings_the_last_two_parts_of_the_turned_number_from_behind_where_the_tick_of_the_world_of_marks_brings_the_first_two
    (onlyAt c ⟨1, 0, 0, 0⟩) (ahead 2 c) _ _ rfl rfl)
  have t2 := (the_rules_record_onto_the_third_axis_brings_the_last_two_parts_of_the_turned_number_from_behind_where_the_tick_of_the_world_of_marks_brings_the_first_two
    (onlyAt c ⟨0, 0, 0, -1⟩) (ahead 2 c) _ _ rfl rfl)
  rw [hbk] at t1 t2
  constructor
  · rw [t1.2, t2.2]
    simp [onlyAt, hah, relay]
  · intro h
    have hz := congrArg Headings6.pz h
    rw [t1.1.1, t2.1.1] at hz
    have hr := congrArg Num4.r hz
    simp [onlyAt, relay] at hr

end APFSib.TheLinksRoundTheAxes
