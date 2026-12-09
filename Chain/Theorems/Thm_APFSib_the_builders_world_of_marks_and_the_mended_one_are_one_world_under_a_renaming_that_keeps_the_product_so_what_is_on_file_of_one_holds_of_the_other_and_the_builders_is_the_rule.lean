/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_builders_world_of_marks_and_the_mended_one_are_one_world_under_a_renaming_that_keeps_the_product_so_what_is_on_file_of_one_holds_of_the_other_and_the_builders_is_the_rule
title: The check. The builder's world of marks and this seat's mended one are one world under a renaming, a
 number with its two middle parts turned over, which keeps the product and the weight and turns the
 knock's sense over. So what is on file of the one holds of the other, read through it; and the builder's
 world of marks, as supplied, is the rule on file on every axis, round after round, when its number is
 laid with its two middle parts turned over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 21:19 Pacific: "Check first then index", to
 this seat's Next line: check which of the old world-of-marks statements survive the mend. A direction;
 not a ruling. ON FILE, each imported and not changed. The builder's turn to the next axis and his tick
 (19 November); his rule with three directions and his laying on the first axis; this seat's tick through
 links and through maps (27 November); this seat's mended world and its statements of 21:00 today; this
 seat's statement of 19:09 today on a whole power of the quarter turn. The tree was searched for a
 renaming set against the turn to the next axis or the tick; this seat's two conventions (row 430) turn
 the second and fourth parts over at a place and are not said of the tick. None on file is this.
status: PROVED, of SUPPLIED data: the builder's world of marks and rule with three directions, and this
 seat's mended world. Arithmetic.
statement: in words. The renaming is a number with its second and third parts turned over.
 1. Done twice it is the number. It keeps the weight. It is the product by the third unit before and minus
    the third unit after. It keeps the product. It turns the first unit over.
 2. It carries the builder's turn to the next axis to the mended turn.
 3. It carries the builder's tick onto any axis to the mended tick.
 4. So it carries any run of the builder's ticks, along any list of axes, to the same run of mended ticks.
 5. It carries the tick through any maps on what crosses a step to the mended tick through those maps
    read through it.
 6. A link of a count of quarter turns, read through it, is the link of minus that count.
 7. So this seat's tick through links is carried to the mended tick through the links with every count
    turned to its minus.
 8. The builder's tick onto the second axis is the rule's record, on a field laid on the first axis with
    its two middle parts turned over.
 9. The same for his tick onto the third axis.
 10. The same for his tick onto the first axis, with the product by two less two units from the near side.
 11. So any count of rounds of the rule, on a field so laid, is that count of rounds of the builder's
     world of marks, each round ending with two less two units from the near side.
 12. Laid so, the knock's quarter turn of the number is the product by minus the unit from the far side
     on the headings; laid as on 19 November it is the product by the unit.
 13. Control. The two layings on the first axis differ on the first unit.
note: What it shows. Nothing on file of the builder's world of marks is lost by the mend: the two are one
 world, read with the knock's sense one way or the other. And the builder's world of marks is the rule on
 file all the way round; what does not go past the first record is his laying of 19 November, as this
 seat's file of 19:28 shows, not the world. That the three turns act alike is true of his world as he
 supplied it. WHAT IT DOES NOT SHOW. Which sense of the knock is the right one: by this file it is a
 naming. Anything on the side of a loop's turn, which is the builder's to derive. That the rule on file is
 the ledger's rule, or that any of this is under the ends of the chain. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ANumberWithItsTwoMiddlePartsTurnedOver
import Definitions.Def_APFSib_TheWorldOfMarksWithTheTurnMended
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_AFieldOnTheHops
import Theorems.Thm_APFSib_on_a_field_laid_on_an_axis_the_far_side_on_the_six_headings_is_the_numbers_near_side_so_a_record_with_a_field_on_the_hops_is_a_tick_through_links_that_turn_from_the_near_side
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.OneWorldUnderARenaming

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFSib.MendedMarks APFSib.Links

/-- **1. Done twice the renaming is the number. It keeps the weight. It is the product by the third unit
before and minus the third unit after. It keeps the product. It turns the first unit over.** -/
theorem turning_the_two_middle_parts_over_twice_is_the_number_it_keeps_the_weight_and_the_product_and_it_is_the_product_by_the_third_unit_before_and_minus_it_after
    (p q : Num4) :
    midOver (midOver q) = q ∧
      (midOver q).r * (midOver q).r + (midOver q).x * (midOver q).x + (midOver q).y * (midOver q).y +
          (midOver q).z * (midOver q).z =
        q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z ∧
      midOver q = qmul (qmul ⟨0, 0, 0, 1⟩ q) ⟨0, 0, 0, -1⟩ ∧
      midOver (qmul p q) = qmul (midOver p) (midOver q) ∧
      midOver ⟨0, 1, 0, 0⟩ = ⟨0, -1, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp only [midOver, neg_neg]
  · simp only [midOver]
    ring
  · ext <;> simp only [midOver, qmul] <;> ring
  · ext <;> simp only [midOver, qmul] <;> ring
  · ext <;> simp only [midOver, neg_zero]

/-- **2. The renaming carries the builder's turn to the next axis to the mended turn.** -/
theorem the_renaming_carries_the_builders_turn_to_the_next_axis_to_the_mended_turn (q : Num4) :
    relayM (midOver q) = midOver (relay q) := by
  ext <;> simp only [relayM, midOver, relay] <;> ring

/-- **3. It carries the builder's tick onto any axis to the mended tick.** -/
theorem the_renaming_carries_the_builders_tick_onto_any_axis_to_the_mended_tick
    (k : Fin 3) (ψ : V3 → Num4) :
    tickM k (fun p => midOver (ψ p)) = fun p => midOver (tickField k ψ p) := by
  funext p
  ext <;> simp only [tickM, tickField, relayM, midOver, relay] <;> ring

/-- **4. So it carries any run of the builder's ticks, along any list of axes, to the same run of mended
ticks.** -/
theorem the_renaming_carries_any_run_of_the_builders_ticks_to_the_same_run_of_mended_ticks
    (ks : List (Fin 3)) (ψ : V3 → Num4) :
    ks.foldl (fun φ k => tickM k φ) (fun p => midOver (ψ p)) =
      fun p => midOver (ks.foldl (fun φ k => tickField k φ) ψ p) := by
  induction ks generalizing ψ with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [the_renaming_carries_the_builders_tick_onto_any_axis_to_the_mended_tick k ψ]
    exact ih (tickField k ψ)

/-- **5. It carries the tick through any maps on what crosses a step to the mended tick through those maps
read through it.** -/
theorem the_renaming_carries_the_tick_through_any_maps_to_the_mended_tick_through_those_maps_read_through_it
    (k : Fin 3) (fwd bwd : V3 → Num4 → Num4) (ψ : V3 → Num4) :
    tickMThrough k (fun p q => midOver (fwd p (midOver q))) (fun p q => midOver (bwd p (midOver q)))
        (fun p => midOver (ψ p)) =
      fun p => midOver (tickThroughMaps k fwd bwd ψ p) := by
  have hh : ∀ q : Num4, midOver (midOver q) = q := fun q => by
    ext <;> simp only [midOver, neg_neg]
  funext p
  simp only [tickMThrough, tickThroughMaps, trueFrom,
    the_renaming_carries_the_builders_turn_to_the_next_axis_to_the_mended_turn, hh]
  rfl

/-- **6. A link of a count of quarter turns, read through the renaming, is the link of minus that
count.** -/
theorem a_link_of_a_count_of_quarter_turns_read_through_the_renaming_is_the_link_of_minus_that_count
    (n : ZMod 4) (q : Num4) :
    midOver (iPow n (midOver q)) = iPow (-n) q := by
  have hh : ∀ q : Num4, midOver (midOver q) = q := fun q => by
    ext <;> simp only [midOver, neg_neg]
  have hp : ∀ p q : Num4, midOver (qmul p q) = qmul (midOver p) (midOver q) := fun p q => by
    ext <;> simp only [midOver, qmul] <;> ring
  have key : ∀ n : ZMod 4, midOver (iPow n ⟨1, 0, 0, 0⟩) = iPow (-n) ⟨1, 0, 0, 0⟩ := by
    intro n
    fin_cases n <;> rfl
  rw [(APFSib.TheFarSideOnTheHeadings.a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
      n (midOver q)).1,
    (APFSib.TheFarSideOnTheHeadings.a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
      (-n) q).1, hp, hh, key]

/-- **7. So this seat's tick through links is carried to the mended tick through the links with every
count turned to its minus.** -/
theorem this_seats_tick_through_links_is_carried_to_the_mended_tick_through_the_links_with_every_count_turned_to_its_minus
    (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickMThrough k (fun p q => iPow (-(lnk (behind k p))) q) (fun p q => iPow (lnk p) q)
        (fun p => midOver (ψ p)) =
      fun p => midOver (tickThrough k lnk ψ p) := by
  have e := the_renaming_carries_the_tick_through_any_maps_to_the_mended_tick_through_those_maps_read_through_it
    k (fun p q => iPow (lnk (behind k p)) q) (fun p q => iPow (-(lnk p)) q) ψ
  simp only [a_link_of_a_count_of_quarter_turns_read_through_the_renaming_is_the_link_of_minus_that_count,
    neg_neg] at e
  exact e

/-- **8. The builder's tick onto the second axis is the rule's record, on a field laid on the first axis
with its two middle parts turned over.** -/
theorem the_builders_tick_onto_the_second_axis_is_the_rules_record_on_a_field_laid_on_the_first_with_its_two_middle_parts_turned_over
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidFirst (midOver (ψ p'))) p = laidSecond (midOver (tickField 1 ψ p)) := by
  have hb : behind 1 p = ⟨p.x, p.y - 1, p.z⟩ := rfl
  have ha : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidFirst, laidSecond, onFirstAxis, midOver, tickField,
      relay, hb, ha, qmul, nadd] <;>
    ring

/-- **9. The same for his tick onto the third axis.** -/
theorem the_builders_tick_onto_the_third_axis_is_the_rules_record_on_a_field_laid_on_the_second_with_its_two_middle_parts_turned_over
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidSecond (midOver (ψ p'))) p = laidThird (midOver (tickField 2 ψ p)) := by
  have hb : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl
  have ha : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidSecond, laidThird, midOver, tickField, relay, hb, ha,
      qmul, nadd] <;>
    ring

/-- **10. The same for his tick onto the first axis, with the product by two less two units from the near
side.** -/
theorem the_builders_tick_onto_the_first_axis_times_two_less_two_units_is_the_rules_record_on_a_field_laid_on_the_third_with_its_two_middle_parts_turned_over
    (ψ : V3 → Num4) (p : V3) :
    fieldStep3N (fun p' => laidThird (midOver (ψ p'))) p =
      laidFirst (midOver (qmul ⟨2, -2, 0, 0⟩ (tickField 0 ψ p))) := by
  have hb : behind 0 p = ⟨p.x - 1, p.y, p.z⟩ := rfl
  have ha : ahead 0 p = ⟨p.x + 1, p.y, p.z⟩ := rfl
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidThird, laidFirst, onFirstAxis, midOver, tickField,
      relay, hb, ha, qmul, nadd] <;>
    ring

/-- **11. So any count of rounds of the rule, on a field so laid, is that count of rounds of the builder's
world of marks, each round ending with two less two units from the near side.** -/
theorem any_count_of_rounds_of_the_rule_on_a_field_laid_with_its_two_middle_parts_turned_over_is_that_count_of_rounds_of_the_builders_world_of_marks
    (ψ : V3 → Num4) (n : ℕ) :
    (fun Ψ : V3 → Headings6 => fieldStep3N (fieldStep3N (fieldStep3N Ψ)))^[n]
        (fun p => laidFirst (midOver (ψ p))) =
      fun p => laidFirst (midOver
        (((fun φ : V3 → Num4 => fun p' =>
          qmul ⟨2, -2, 0, 0⟩ (tickField 0 (tickField 2 (tickField 1 φ)) p'))^[n] ψ) p)) := by
  have one : ∀ φ : V3 → Num4,
      fieldStep3N (fieldStep3N (fieldStep3N (fun p => laidFirst (midOver (φ p))))) =
        fun p => laidFirst (midOver
          (qmul ⟨2, -2, 0, 0⟩ (tickField 0 (tickField 2 (tickField 1 φ)) p))) := by
    intro φ
    have e1 : fieldStep3N (fun p => laidFirst (midOver (φ p))) =
        fun p => laidSecond (midOver (tickField 1 φ p)) :=
      funext
        (the_builders_tick_onto_the_second_axis_is_the_rules_record_on_a_field_laid_on_the_first_with_its_two_middle_parts_turned_over
          φ)
    have e2 : fieldStep3N (fun p => laidSecond (midOver (tickField 1 φ p))) =
        fun p => laidThird (midOver (tickField 2 (tickField 1 φ) p)) :=
      funext
        (the_builders_tick_onto_the_third_axis_is_the_rules_record_on_a_field_laid_on_the_second_with_its_two_middle_parts_turned_over
          (tickField 1 φ))
    have e3 : fieldStep3N (fun p => laidThird (midOver (tickField 2 (tickField 1 φ) p))) =
        fun p => laidFirst (midOver
          (qmul ⟨2, -2, 0, 0⟩ (tickField 0 (tickField 2 (tickField 1 φ)) p))) :=
      funext
        (the_builders_tick_onto_the_first_axis_times_two_less_two_units_is_the_rules_record_on_a_field_laid_on_the_third_with_its_two_middle_parts_turned_over
          (tickField 2 (tickField 1 φ)))
    rw [e1, e2, e3]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact one _

/-- **12. Laid so, the knock's quarter turn of the number is the product by minus the unit from the far
side on the headings; laid as on 19 November it is the product by the unit.** -/
theorem laid_with_its_two_middle_parts_turned_over_the_knocks_quarter_turn_is_the_product_by_minus_the_unit_from_the_far_side_and_laid_as_on_19_November_by_the_unit
    (q : Num4) :
    h6rmul (laidFirst (midOver q)) ⟨0, -1, 0, 0⟩ = laidFirst (midOver (qmul ⟨0, 1, 0, 0⟩ q)) ∧
      h6rmul (laidFirst q) ⟨0, 1, 0, 0⟩ = laidFirst (qmul ⟨0, 1, 0, 0⟩ q) := by
  constructor <;> ext <;> simp only [h6rmul, laidFirst, onFirstAxis, midOver, qmul] <;> ring

/-- **13. Control. The two layings on the first axis differ on the first unit.** -/
theorem the_two_layings_on_the_first_axis_differ_on_the_first_unit :
    laidFirst (midOver ⟨0, 1, 0, 0⟩) ≠ laidFirst ⟨0, 1, 0, 0⟩ := by
  intro h
  have hx := congrArg Num4.x (congrArg Headings6.px h)
  simp [laidFirst, onFirstAxis, midOver] at hx

end APFSib.OneWorldUnderARenaming
