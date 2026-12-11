/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_with_the_turn_mended_the_tick_of_the_world_of_marks_is_the_rules_record_onto_each_of_the_three_axes_round_after_round_and_the_links_go_round_with_it_from_the_near_side
title: The world of marks, mended. With the last two parts of the turn to the next axis turned over, the
 tick is the rule's record onto each of the three axes, round after round, each round ending with the
 product by two and two units from the near side; and the links go round with it, from the near side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 20:47 Pacific: "Six works of marks first", to
 this seat's Next line of 19:30: type the world of marks with the mended turn and check it is the rule
 round the whole round. Read as: fix the world of marks first. A direction; not a ruling. ON FILE, each
 imported and not changed. The builder's rule with three directions, his table onto the next axis and his
 laying on the first axis (19 November); his record with a field on the hops (20 November); his turn to
 the next axis and his tick (19 November). This seat's file of 19:28 today: the supplied tick is the rule
 on its first record and not on its second. The definitions of the mended world are this seat's, in
 Def_APFSib_TheWorldOfMarksWithTheTurnMended. The tree was searched for a turn or a tick with the last two
 parts turned over; none is on file.
status: PROVED, of SUPPLIED data: the builder's rule with three directions and his record with a field on
 the hops, and this seat's mended turn, tick and layings. Arithmetic.
statement: in words.
 1. The mended turn is the builder's turn with its last two parts turned over, and the mended tick is his
    tick with its last two parts turned over at every place.
 2. The rule's record onto the second axis, on a field laid on the first, is the mended tick onto the
    second axis, laid on the second.
 3. The rule's record onto the third axis, on a field laid on the second, is the mended tick onto the third
    axis, laid on the third.
 4. The rule's record onto the first axis, on a field laid on the third, is the mended tick onto the first
    axis times two and two units from the near side, laid on the first.
 5. So three records of the rule, on a field laid on the first axis, are one round of the mended world,
    laid on the first axis.
 6. And any count of rounds of the rule is that count of rounds of the mended world.
 7. A product from the near side by a number on its first two parts passes through the mended tick.
 8. In place, three mended turns and the round's two and two units are eight times the number.
 9. One record with a field on the hops, on a field laid on the first axis, is the mended tick onto the
    second axis with each hop's number multiplying from the near side, laid on the second.
 10. The same from the second axis onto the third.
 11. The same from the third axis onto the first, with the round's two and two units.
 12. Control. The mended tick is not the supplied tick: on the field with the first unit part at every
     place they differ at every place.
 Statements 9 to 11 are said where every hop's number is on its first two parts.
note: What it shows. One turn, the same on all three axes, makes the world of marks the rule on file: the
 builder's turn with its last two parts turned over. The three turns then act alike, as the builder's
 header supplied, and the links of both seats go round all three axes in it. WHAT IT DOES NOT SHOW. That
 the supplied world of marks is to be replaced: that is the builder's and the author's. Which statements
 on file of the supplied world hold of the mended one. Anything for a hop number with a third or fourth
 part. That the rule on file is the ledger's rule, or that any of this is under the ends of the chain. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfMarksWithTheTurnMended
import Definitions.Def_APFPaper6_AFieldOnTheHops
import Definitions.Def_APFPaper6_MarkAndMaking
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheMendedWorldOfMarks

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFSib.MendedMarks

/-- **1. The mended turn is the builder's turn with its last two parts turned over, and the mended tick is
his tick with its last two parts turned over at every place.** -/
theorem the_mended_turn_is_the_builders_turn_with_its_last_two_parts_turned_over_and_so_is_the_mended_tick_at_every_place
    (q : Num4) (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    relayM q = ⟨(relay q).r, (relay q).x, -(relay q).y, -(relay q).z⟩ ∧
      tickM k ψ p =
        ⟨(tickField k ψ p).r, (tickField k ψ p).x, -(tickField k ψ p).y, -(tickField k ψ p).z⟩ :=
  ⟨rfl, rfl⟩

/-- **2. The rule's record onto the second axis, on a field laid on the first, is the mended tick onto the
second axis, laid on the second.** -/
theorem the_rules_record_onto_the_second_axis_on_a_field_laid_on_the_first_is_the_mended_tick_laid_on_the_second
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidFirst (ψ p')) p = laidSecond (tickM 1 ψ p) := by
  have hb : behind 1 p = ⟨p.x, p.y - 1, p.z⟩ := rfl
  have ha : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidFirst, laidSecond, onFirstAxis, tickM, relayM, hb, ha,
      qmul, nadd] <;>
    ring

/-- **3. The rule's record onto the third axis, on a field laid on the second, is the mended tick onto the
third axis, laid on the third.** -/
theorem the_rules_record_onto_the_third_axis_on_a_field_laid_on_the_second_is_the_mended_tick_laid_on_the_third
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidSecond (ψ p')) p = laidThird (tickM 2 ψ p) := by
  have hb : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl
  have ha : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidSecond, laidThird, tickM, relayM, hb, ha, qmul,
      nadd] <;>
    ring

/-- **4. The rule's record onto the first axis, on a field laid on the third, is the mended tick onto the
first axis times two and two units from the near side, laid on the first.** -/
theorem the_rules_record_onto_the_first_axis_on_a_field_laid_on_the_third_is_the_mended_tick_times_two_and_two_units_from_the_near_side_laid_on_the_first
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidThird (ψ p')) p = laidFirst (qmul ⟨2, 2, 0, 0⟩ (tickM 0 ψ p)) := by
  have hb : behind 0 p = ⟨p.x - 1, p.y, p.z⟩ := rfl
  have ha : ahead 0 p = ⟨p.x + 1, p.y, p.z⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidThird, laidFirst, onFirstAxis, tickM, relayM, hb, ha,
      qmul, nadd] <;>
    ring

/-- **5. So three records of the rule, on a field laid on the first axis, are one round of the mended
world, laid on the first axis.** -/
theorem three_records_of_the_rule_on_a_field_laid_on_the_first_axis_are_one_round_of_the_mended_world_laid_on_the_first_axis
    (ψ : V3 → Num4) :
    fieldStep3N (fieldStep3N (fieldStep3N (fun p => laidFirst (ψ p)))) =
      fun p => laidFirst (roundM ψ p) := by
  have e1 : fieldStep3N (fun p => laidFirst (ψ p)) = fun p => laidSecond (tickM 1 ψ p) :=
    funext
      (the_rules_record_onto_the_second_axis_on_a_field_laid_on_the_first_is_the_mended_tick_laid_on_the_second
        ψ)
  have e2 : fieldStep3N (fun p => laidSecond (tickM 1 ψ p)) =
      fun p => laidThird (tickM 2 (tickM 1 ψ) p) :=
    funext
      (the_rules_record_onto_the_third_axis_on_a_field_laid_on_the_second_is_the_mended_tick_laid_on_the_third
        (tickM 1 ψ))
  have e3 : fieldStep3N (fun p => laidThird (tickM 2 (tickM 1 ψ) p)) =
      fun p => laidFirst (qmul ⟨2, 2, 0, 0⟩ (tickM 0 (tickM 2 (tickM 1 ψ)) p)) :=
    funext
      (the_rules_record_onto_the_first_axis_on_a_field_laid_on_the_third_is_the_mended_tick_times_two_and_two_units_from_the_near_side_laid_on_the_first
        (tickM 2 (tickM 1 ψ)))
  rw [e1, e2, e3]
  rfl

/-- **6. And any count of rounds of the rule is that count of rounds of the mended world.** -/
theorem any_count_of_rounds_of_the_rule_on_a_field_laid_on_the_first_axis_is_that_count_of_rounds_of_the_mended_world
    (ψ : V3 → Num4) (n : ℕ) :
    (fun Ψ : V3 → Headings6 => fieldStep3N (fieldStep3N (fieldStep3N Ψ)))^[n]
        (fun p => laidFirst (ψ p)) =
      fun p => laidFirst (roundM^[n] ψ p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact three_records_of_the_rule_on_a_field_laid_on_the_first_axis_are_one_round_of_the_mended_world_laid_on_the_first_axis
      (roundM^[n] ψ)

/-- **7. A product from the near side by a number on its first two parts passes through the mended
tick.** -/
theorem a_product_from_the_near_side_by_a_number_on_its_first_two_parts_passes_through_the_mended_tick
    (k : Fin 3) (ψ : V3 → Num4) (s t : ℤ) (p : V3) :
    tickM k (fun p' => qmul ⟨s, t, 0, 0⟩ (ψ p')) p = qmul ⟨s, t, 0, 0⟩ (tickM k ψ p) := by
  ext <;> simp only [tickM, relayM, qmul] <;> ring

/-- **8. In place, three mended turns and the round's two and two units are eight times the number.** -/
theorem in_place_three_mended_turns_and_the_rounds_two_and_two_units_are_eight_times_the_number
    (q : Num4) :
    qmul ⟨2, 2, 0, 0⟩ (relayM (relayM (relayM q))) = ⟨8 * q.r, 8 * q.x, 8 * q.y, 8 * q.z⟩ := by
  ext <;> simp only [relayM, qmul] <;> ring

/-- **9. One record with a field on the hops, on a field laid on the first axis, is the mended tick onto
the second axis with each hop's number multiplying from the near side, laid on the second.** -/
theorem one_record_with_a_field_on_the_hops_on_a_field_laid_on_the_first_axis_is_the_mended_tick_through_the_hops_numbers_from_the_near_side_laid_on_the_second
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (ψ : V3 → Num4) (p : V3) :
    fieldStepG tableStep3N g (fun p' => laidFirst (ψ p')) p =
      laidSecond
        (tickMThrough 1 (fun p' q => qmul (g (behind 1 p') .py) q)
          (fun p' q => qmul (g (ahead 1 p') .my) q) ψ p) := by
  have hb : behind 1 p = ⟨p.x, p.y - 1, p.z⟩ := rfl
  have ha : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
  obtain ⟨hy1, hz1⟩ := hg ⟨p.x, p.y - 1, p.z⟩ .py
  obtain ⟨hy2, hz2⟩ := hg ⟨p.x, p.y + 1, p.z⟩ .my
  ext <;>
    simp only [fieldStepG, tableStep3N, laidFirst, laidSecond, onFirstAxis, tickMThrough, relayM,
      hb, ha, qmul, nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **10. The same from the second axis onto the third.** -/
theorem one_record_with_a_field_on_the_hops_on_a_field_laid_on_the_second_axis_is_the_mended_tick_through_the_hops_numbers_from_the_near_side_laid_on_the_third
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (ψ : V3 → Num4) (p : V3) :
    fieldStepG tableStep3N g (fun p' => laidSecond (ψ p')) p =
      laidThird
        (tickMThrough 2 (fun p' q => qmul (g (behind 2 p') .pz) q)
          (fun p' q => qmul (g (ahead 2 p') .mz) q) ψ p) := by
  have hb : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl
  have ha : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
  obtain ⟨hy1, hz1⟩ := hg ⟨p.x, p.y, p.z - 1⟩ .pz
  obtain ⟨hy2, hz2⟩ := hg ⟨p.x, p.y, p.z + 1⟩ .mz
  ext <;>
    simp only [fieldStepG, tableStep3N, laidSecond, laidThird, tickMThrough, relayM, hb, ha, qmul,
      nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **11. The same from the third axis onto the first, with the round's two and two units.** -/
theorem one_record_with_a_field_on_the_hops_on_a_field_laid_on_the_third_axis_is_the_mended_tick_through_the_hops_numbers_times_two_and_two_units_laid_on_the_first
    (g : V3 → Heading → Num4) (hg : ∀ (x : V3) (h : Heading), (g x h).y = 0 ∧ (g x h).z = 0)
    (ψ : V3 → Num4) (p : V3) :
    fieldStepG tableStep3N g (fun p' => laidThird (ψ p')) p =
      laidFirst
        (qmul ⟨2, 2, 0, 0⟩
          (tickMThrough 0 (fun p' q => qmul (g (behind 0 p') .px) q)
            (fun p' q => qmul (g (ahead 0 p') .mx) q) ψ p)) := by
  have hb : behind 0 p = ⟨p.x - 1, p.y, p.z⟩ := rfl
  have ha : ahead 0 p = ⟨p.x + 1, p.y, p.z⟩ := rfl
  obtain ⟨hy1, hz1⟩ := hg ⟨p.x - 1, p.y, p.z⟩ .px
  obtain ⟨hy2, hz2⟩ := hg ⟨p.x + 1, p.y, p.z⟩ .mx
  ext <;>
    simp only [fieldStepG, tableStep3N, laidThird, laidFirst, onFirstAxis, tickMThrough, relayM,
      hb, ha, qmul, nadd, hy1, hz1, hy2, hz2] <;>
    ring

/-- **12. Control. The mended tick is not the supplied tick.** -/
theorem the_mended_tick_is_not_the_supplied_tick_on_the_field_with_the_first_unit_part_at_every_place_they_differ_at_every_place
    (k : Fin 3) (p : V3) :
    tickM k (fun _ => ⟨1, 0, 0, 0⟩) p ≠ tickField k (fun _ => ⟨1, 0, 0, 0⟩) p := by
  intro h
  have hy := congrArg Num4.y h
  simp [tickM, relayM, tickField, relay] at hy

end APFSib.TheMendedWorldOfMarks
