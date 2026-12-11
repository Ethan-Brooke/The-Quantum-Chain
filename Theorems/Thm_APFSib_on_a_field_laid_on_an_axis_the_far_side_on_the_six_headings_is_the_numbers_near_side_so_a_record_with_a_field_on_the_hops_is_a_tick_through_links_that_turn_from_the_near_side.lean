/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_on_a_field_laid_on_an_axis_the_far_side_on_the_six_headings_is_the_numbers_near_side_so_a_record_with_a_field_on_the_hops_is_a_tick_through_links_that_turn_from_the_near_side
title: The two worlds, read together. On a field laid on an axis, the far side on the six headings is the
 laid number's near side; so the builder's record with a field on the hops is a tick through links that
 turn from the near side, and this seat's links of 27 November are his field on the hops with whole powers
 of the unit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 18:54 Pacific: "read and type", to this seat's
 Next line: read the builder's six headings and type the join of the two worlds. A direction; not a ruling.
 ON FILE AND FOUND BY READING, each imported and not changed. The builder's six headings, his table onto
 the next axis and his laying of a number on the first axis (19 November). His statement that the turn to
 the next axis is one record of that table in place, laid on the first axis before and on the second after
 (19 November), and the same of the whole field with its hop: THE JOIN OF THE TWO WORLDS WAS ON FILE. His
 statement that the common quarter turn of a laid number is the product by the unit from the far side on
 the headings (19 November). His statement that a
 product from the far side passes through both tables, and his record with a field on the hops, whose
 numbers multiply from the far side (20 November). This seat's tick through links and through maps (27
 November), and its statement of that day that the product by a number on its first two parts, from the
 near side, goes with the turn to the next axis. The tree was searched for the record with a field on the
 hops set against the tick through maps or through links; no file has statements 6 to 8 below.
status: PROVED, of SUPPLIED data: the builder's rule with three directions, his laying, his turn to the
 next axis, and this seat's tick through links. Arithmetic. No definition is added.
statement: in words.
 1. On a pattern laid on the first axis, the product from the far side by a number on its first two parts
    is the laying of the laid number's product from the near side. The builder's statement of 19 November
    on the common quarter turn is the case of the unit.
 2. The same on the second axis, in the laying his statement of 19 November gives.
 3. So his statement that a product from the far side passes through the table, read on a laid number, is
    the statement that a product from the near side passes through the turn to the next axis. It is proved
    here from his two statements and 1 and 2, and not by a fresh reckoning.
 4. The other way about: the laid number's product from the far side, by a number on its first two parts,
    is the product from the near side on both headings along the axis.
 5. The quarter turn from the near side on the two headings along the first axis comes out of the table as
    the two headings along the second axis changed places, each turned from the near side.
 6. One record with a field on the hops, on a field laid on the first axis, with every hop along the second
    axis carrying a number on its first two parts, is the tick through maps: what arrives from behind and
    from ahead is multiplied from the near side by the number of the hop it came by.
 7. A whole power of the quarter turn is the product from the near side by a number on its first two parts.
 8. So this seat's tick through links is the builder's record with a field on the hops, where a hop with
    the axis carries the link's power of the unit and a hop against it the power that undoes it.
 9. Control. From the far side on the headings, the second unit takes what is laid with the second axis off
    its laying, unless it is nought. So 1, 2 and 6 are said of numbers on their first two parts only.
note: What it shows. The two seats' links are one thing. On the six headings a link's number multiplies
 from the far side; on the one number laid on an axis that is the near side, where the knock turns; and
 such a product passes through the turn to the next axis unchanged. The laid number's own far side is the
 near side on the headings, where the corner numbers act, and no link of either seat multiplies there.
 WHAT IT DOES NOT SHOW. Anything for the records onto the third axis and back onto the first: the builder's
 statement of 19 November is of the first record, and that the three turns act alike is supplied. Anything
 for a hop number with a third or fourth part. That a link's number is forced to multiply from this side.
 That any of this is under the ends of the chain. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_AFieldOnTheHops
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place
import Theorems.Thm_APFPaper6_a_field_on_the_hops_rewriting_place_by_place_and_what_can_turn_one_hand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheFarSideOnTheHeadings

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFSib.Links

/-- **1. On a pattern laid on the first axis, the product from the far side by a number on its first two
parts is the laying of the laid number's product from the near side.** -/
theorem on_a_pattern_laid_on_the_first_axis_the_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_laying_of_the_laid_numbers_product_from_the_near_side
    (a b c d s t : ℤ) :
    h6rmul (onFirstAxis a b c d) ⟨s, t, 0, 0⟩ =
      onFirstAxis (qmul ⟨s, t, 0, 0⟩ ⟨a, b, c, d⟩).r (qmul ⟨s, t, 0, 0⟩ ⟨a, b, c, d⟩).x
        (qmul ⟨s, t, 0, 0⟩ ⟨a, b, c, d⟩).y (qmul ⟨s, t, 0, 0⟩ ⟨a, b, c, d⟩).z := by
  ext <;> simp only [h6rmul, onFirstAxis, qmul] <;> ring

/-- **2. The same on the second axis, in the laying the builder's statement of 19 November gives.** -/
theorem on_a_pattern_laid_on_the_second_axis_the_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_laying_of_the_laid_numbers_product_from_the_near_side
    (q : Num4) (s t : ℤ) :
    h6rmul
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨q.r, q.x, q.x, q.r⟩, ⟨q.y, q.z, -q.z, -q.y⟩, ⟨0, 0, 0, 0⟩,
          ⟨0, 0, 0, 0⟩⟩ ⟨s, t, 0, 0⟩ =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
        ⟨(qmul ⟨s, t, 0, 0⟩ q).r, (qmul ⟨s, t, 0, 0⟩ q).x, (qmul ⟨s, t, 0, 0⟩ q).x,
          (qmul ⟨s, t, 0, 0⟩ q).r⟩,
        ⟨(qmul ⟨s, t, 0, 0⟩ q).y, (qmul ⟨s, t, 0, 0⟩ q).z, -(qmul ⟨s, t, 0, 0⟩ q).z,
          -(qmul ⟨s, t, 0, 0⟩ q).y⟩,
        ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  ext <;> simp only [h6rmul, qmul] <;> ring

/-- **3. The builder's statement that a product from the far side passes through the table, read on a laid
number, is the statement that a product from the near side passes through the turn to the next axis.**
Proved from his two statements and from 1 and 2. -/
theorem the_builders_far_side_through_the_table_read_on_a_laid_number_is_the_near_side_through_the_turn_to_the_next_axis
    (a b c d s t : ℤ) :
    relay (qmul ⟨s, t, 0, 0⟩ ⟨a, b, c, d⟩) = qmul ⟨s, t, 0, 0⟩ (relay ⟨a, b, c, d⟩) := by
  have h := (a_product_from_the_far_side_passes_through_both_tables (onFirstAxis a b c d)
    ⟨s, t, 0, 0⟩).1
  rw [on_a_pattern_laid_on_the_first_axis_the_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_laying_of_the_laid_numbers_product_from_the_near_side,
    the_turn_to_the_next_axis_is_one_record_of_the_rule_in_place,
    the_turn_to_the_next_axis_is_one_record_of_the_rule_in_place,
    on_a_pattern_laid_on_the_second_axis_the_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_laying_of_the_laid_numbers_product_from_the_near_side]
    at h
  have hp := congrArg Headings6.py h
  have hm := congrArg Headings6.my h
  have e1 := congrArg Num4.r hp
  have e2 := congrArg Num4.x hp
  have e3 := congrArg Num4.r hm
  have e4 := congrArg Num4.x hm
  ext
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- **4. The laid number's product from the far side, by a number on its first two parts, is the product
from the near side on both headings along the axis.** -/
theorem the_laid_numbers_product_from_the_far_side_by_a_number_on_its_first_two_parts_is_the_product_from_the_near_side_on_both_headings_along_the_axis
    (a b c d s t : ℤ) :
    (onFirstAxis (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).r (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).x
        (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).y (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).z).px =
        qmul ⟨s, t, 0, 0⟩ (onFirstAxis a b c d).px ∧
      (onFirstAxis (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).r (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).x
        (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).y (qmul ⟨a, b, c, d⟩ ⟨s, t, 0, 0⟩).z).mx =
        qmul ⟨s, t, 0, 0⟩ (onFirstAxis a b c d).mx := by
  constructor <;> ext <;> simp only [onFirstAxis, qmul] <;> ring

/-- **5. The quarter turn from the near side on the two headings along the first axis comes out of the
table as the two headings along the second axis changed places, each turned from the near side.** -/
theorem the_quarter_turn_from_the_near_side_on_the_headings_along_the_first_axis_comes_out_of_the_table_as_the_headings_along_the_second_changed_places_each_turned_from_the_near_side
    (X : Headings6) :
    (tableStep3N ⟨qmul ⟨0, 1, 0, 0⟩ X.px, qmul ⟨0, 1, 0, 0⟩ X.mx, X.py, X.my, X.pz, X.mz⟩).py =
        qmul ⟨0, 1, 0, 0⟩ (tableStep3N X).my ∧
      (tableStep3N ⟨qmul ⟨0, 1, 0, 0⟩ X.px, qmul ⟨0, 1, 0, 0⟩ X.mx, X.py, X.my, X.pz, X.mz⟩).my =
        qmul ⟨0, 1, 0, 0⟩ (tableStep3N X).py := by
  constructor <;> ext <;> simp only [tableStep3N, qmul, nadd] <;> ring

/-- **6. One record with a field on the hops, on a field laid on the first axis, is the tick through maps
that multiply from the near side by the hops' numbers.** Said where every hop along the second axis
carries a number on its first two parts. -/
theorem one_record_with_a_field_on_the_hops_on_a_field_laid_on_the_first_axis_is_the_tick_through_maps_that_multiply_from_the_near_side_by_the_hops_numbers
    (g : V3 → Heading → Num4)
    (hg : ∀ x : V3, ((g x .py).y = 0 ∧ (g x .py).z = 0) ∧ ((g x .my).y = 0 ∧ (g x .my).z = 0))
    (ψ : V3 → Num4) (p : V3) (T : Num4)
    (hT : T = tickThroughMaps 1 (fun p' q => qmul (g (behind 1 p') .py) q)
      (fun p' q => qmul (g (ahead 1 p') .my) q) ψ p) :
    fieldStepG tableStep3N g (fun p' => onFirstAxis (ψ p').r (ψ p').x (ψ p').y (ψ p').z) p =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨T.r, T.x, T.x, T.r⟩, ⟨T.y, T.z, -T.z, -T.y⟩, ⟨0, 0, 0, 0⟩,
        ⟨0, 0, 0, 0⟩⟩ := by
  subst hT
  have hb : behind 1 p = ⟨p.x, p.y - 1, p.z⟩ := rfl
  have ha : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
  obtain ⟨⟨hy1, hz1⟩, -⟩ := hg ⟨p.x, p.y - 1, p.z⟩
  obtain ⟨-, ⟨hy2, hz2⟩⟩ := hg ⟨p.x, p.y + 1, p.z⟩
  simp only [fieldStepG, the_turn_to_the_next_axis_is_one_record_of_the_rule_in_place,
    tickThroughMaps, trueFrom, hb, ha]
  ext <;> simp only [qmul, relay, hy1, hz1, hy2, hz2] <;> ring

/-- **7. A whole power of the quarter turn is the product from the near side by a number on its first two
parts.** -/
theorem a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
    (n : ZMod 4) (q : Num4) :
    iPow n q = qmul (iPow n ⟨1, 0, 0, 0⟩) q ∧ (iPow n ⟨1, 0, 0, 0⟩).y = 0 ∧
      (iPow n ⟨1, 0, 0, 0⟩).z = 0 := by
  have key : ∀ m : ℕ, iTurn^[m] q = qmul (iTurn^[m] ⟨1, 0, 0, 0⟩) q ∧
      (iTurn^[m] ⟨1, 0, 0, 0⟩).y = 0 ∧ (iTurn^[m] ⟨1, 0, 0, 0⟩).z = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, rfl, rfl⟩
      ext <;> simp [qmul]
    | succ m ih =>
      obtain ⟨e, hy, hz⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp only [iTurn, turnInPlace, qmul] <;> ring
      · simp only [iTurn, turnInPlace, qmul, hz]
        ring
      · simp only [iTurn, turnInPlace, qmul, hy]
        ring
  exact key n.val

/-- **8. This seat's tick through links is the builder's record with a field on the hops, where a hop
with the axis carries the link's power of the unit and a hop against it the power that undoes it.** -/
theorem this_seats_tick_through_links_is_the_builders_record_with_a_field_on_the_hops_whose_numbers_are_whole_powers_of_the_unit
    (lnk : V3 → ZMod 4) (g : V3 → Heading → Num4)
    (hpy : ∀ x : V3, g x .py = iPow (lnk x) ⟨1, 0, 0, 0⟩)
    (hmy : ∀ x : V3, g (ahead 1 x) .my = iPow (-(lnk x)) ⟨1, 0, 0, 0⟩)
    (ψ : V3 → Num4) (p : V3) (T : Num4) (hT : T = tickThrough 1 lnk ψ p) :
    fieldStepG tableStep3N g (fun p' => onFirstAxis (ψ p').r (ψ p').x (ψ p').y (ψ p').z) p =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨T.r, T.x, T.x, T.r⟩, ⟨T.y, T.z, -T.z, -T.y⟩, ⟨0, 0, 0, 0⟩,
        ⟨0, 0, 0, 0⟩⟩ := by
  have back : ∀ x : V3, ahead 1 (behind 1 x) = x := by
    intro x
    have hb : behind 1 x = ⟨x.x, x.y - 1, x.z⟩ := rfl
    have ha : ahead 1 (⟨x.x, x.y - 1, x.z⟩ : V3) = ⟨x.x, x.y - 1 + 1, x.z⟩ := rfl
    rw [hb, ha]
    ext <;> simp
  have hg : ∀ x : V3, ((g x .py).y = 0 ∧ (g x .py).z = 0) ∧ ((g x .my).y = 0 ∧ (g x .my).z = 0) := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [hpy x]
      exact (a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
        (lnk x) ⟨1, 0, 0, 0⟩).2
    · have e := hmy (behind 1 x)
      rw [back x] at e
      rw [e]
      exact (a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
        (-(lnk (behind 1 x))) ⟨1, 0, 0, 0⟩).2
  refine one_record_with_a_field_on_the_hops_on_a_field_laid_on_the_first_axis_is_the_tick_through_maps_that_multiply_from_the_near_side_by_the_hops_numbers
    g hg ψ p T ?_
  rw [hT]
  simp only [tickThrough, tickThroughMaps, hpy, hmy]
  rw [(a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
      (lnk (behind 1 p)) (relay (ψ (behind 1 p)))).1,
    (a_whole_power_of_the_quarter_turn_is_the_product_from_the_near_side_by_a_number_on_its_first_two_parts
      (-(lnk p)) (relay (ψ (ahead 1 p)))).1]

/-- **9. Control. From the far side on the headings, the second unit takes what is laid with the second
axis off its laying, unless it is nought.** -/
theorem from_the_far_side_the_second_unit_takes_what_is_laid_with_the_second_axis_off_its_laying_unless_it_is_nought
    (A B A' B' : ℤ) (h : qmul ⟨A, B, B, A⟩ ⟨0, 0, 1, 0⟩ = ⟨A', B', B', A'⟩) : A = 0 ∧ B = 0 := by
  have e1 := congrArg Num4.r h
  have e2 := congrArg Num4.x h
  have e3 := congrArg Num4.y h
  have e4 := congrArg Num4.z h
  simp only [qmul] at e1 e2 e3 e4
  constructor <;> linarith

end APFSib.TheFarSideOnTheHeadings
