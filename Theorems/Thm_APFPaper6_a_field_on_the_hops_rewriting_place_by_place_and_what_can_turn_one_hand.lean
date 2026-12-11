/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_field_on_the_hops_rewriting_place_by_place_and_what_can_turn_one_hand
title: A field on the hops of the rule now on file with three directions: with one on every hop it is the rule; rewriting the numbers place by place, made up for on the hops, passes through every record; the shift two hops along the middle axis passes through every record of the rule with no field; and an operation made of staying and of that shift, with a plain number on each, keeps the weight of every wave only if one of the two is absent
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 15:44 HST, to this seat's question "Shall I put a field on the hops
 next and test whether anything can act on one hand?": "Yes". A direction; no ruling.
 Def_APFPaper6_AFieldOnTheHops (this pass). Thm_APFPaper6_a_place_is_a_two_component_carrier (pass
 81), where a product from the far side passes through every table; that step is proved again here so
 that this file does not lean on that one. Thm_APFPaper6_the_partners_of_a_wave (pass 77) and
 NOTE_derivation_pass_122: the two hands sit a quarter turn a hop apart along the middle axis.
consumes_inputs: none.
statement: on the grid world's own data with three directions.
 (with_one_on_every_hop_the_record_is_the_record_of_the_rule_on_file) with the plain number one on
 every hop, the record with the table onto the next axis, with the table onto the axis before, and
 with no table, is the record of the rule now on file of that kind.
 (a_product_from_the_far_side_passes_through_both_tables) a product from the far side passes through
 the table onto the next axis and the table onto the axis before.
 (rewriting_place_by_place_passes_through_a_record_with_a_field_on_the_hops) for any table that a
 product from the far side passes through, any field on the hops, and any rewriting by numbers each of
 which times its mirror is the plain number one: the record with the made-up hop numbers, on the
 rewritten pattern, is the rewriting of the record on the pattern.
 (rewriting_place_by_place_passes_through_every_record_of_the_rule_on_file_with_a_field) that, for
 each of the three kinds of record.
 (the_shift_two_hops_along_the_middle_axis_passes_through_every_record) for the rule with no field:
 a record of each kind on the pattern moved two hops along the middle axis is that record on the
 pattern, moved two hops along the middle axis.
 (staying_and_shifting_keep_the_weight_of_every_wave_only_if_one_of_them_is_absent) take an operation
 that leaves a wave where it is times a two-part number a, and adds the wave shifted times a two-part
 number b. On the three waves that the shift carries to themselves, to a quarter turn on and to
 their reverse, the operation multiplies by a plus b, a plus b a quarter turn on, and a less b. If
 those three have one weight, then a is nothing or b is nothing.
reading: a field of this kind can be put on the hops and the numbers rewritten place by place with
 nothing changed but the rewriting. The last two theorems bear on the hands: the shift along the
 middle axis is something the rule with no field lets through, and it reads the hand; but a turn of
 one hand against the other by an angle between nothing and a half turn cannot be made from staying
 and one shift. BY MACHINE such a turn exists and reaches every distance along the middle axis.
not_claimed: that a field in the ledger is a number on every hop taken from the far side: this
 seat's choice. That the rewriting numbers have to be plain: the theorem holds for any number that
 times its mirror is one, though only plain ones keep the two headings of an axis apart (pass 122).
 That no operation of longer reach keeps every weight and turns one hand by an angle between: by hand
 only. That the shift along the middle axis passes through the records when there is a field: BY
 MACHINE it does not when the field has round trips in a plane holding the middle axis. Anything for
 two things. A chance. Born.
-/
import Definitions.Def_APFPaper6_AFieldOnTheHops
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- With one on every hop the record is the record of the rule now on file. -/
theorem with_one_on_every_hop_the_record_is_the_record_of_the_rule_on_file (ψ : V3 → Headings6) :
    fieldStepG tableStep3N (fun _ _ => ⟨1, 0, 0, 0⟩) ψ = fieldStep3N ψ ∧
      fieldStepG tableStep3P (fun _ _ => ⟨1, 0, 0, 0⟩) ψ = fieldStep3P ψ ∧
      fieldStepG (fun X => X) (fun _ _ => ⟨1, 0, 0, 0⟩) ψ = fieldStep3S ψ := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x <;> ext <;>
    simp [fieldStepG, fieldStep3N, fieldStep3P, fieldStep3S, qmul]

/-- A product from the far side passes through both tables. -/
theorem a_product_from_the_far_side_passes_through_both_tables (X : Headings6) (v : Num4) :
    tableStep3N (h6rmul X v) = h6rmul (tableStep3N X) v ∧
      tableStep3P (h6rmul X v) = h6rmul (tableStep3P X) v := by
  constructor <;> ext <;> simp only [tableStep3N, tableStep3P, h6rmul, qmul, nadd] <;> ring

/-- Rewriting place by place, made up for on the hops, passes through a record. -/
theorem rewriting_place_by_place_passes_through_a_record_with_a_field_on_the_hops
    (tab : Headings6 → Headings6)
    (htab : ∀ (X : Headings6) (v : Num4), tab (h6rmul X v) = h6rmul (tab X) v)
    (u : V3 → Num4) (hu : ∀ x : V3, qmul (u x) (qconj (u x)) = ⟨1, 0, 0, 0⟩)
    (g : V3 → Heading → Num4) (ψ : V3 → Headings6) :
    fieldStepG tab (rewriteHops u g) (rewriteAt u ψ) = rewriteAt u (fieldStepG tab g ψ) := by
  have assoc : ∀ a b c : Num4, qmul (qmul a b) c = qmul a (qmul b c) := by
    intro a b c
    ext <;> simp only [qmul] <;> ring
  have one : ∀ a : Num4, qmul ⟨1, 0, 0, 0⟩ a = a := by
    intro a
    ext <;> simp [qmul]
  have comp : ∀ t v G w : Num4, qmul v (qconj v) = ⟨1, 0, 0, 0⟩ →
      qmul (qmul t v) (qmul (qmul (qconj v) G) w) = qmul (qmul t G) w := by
    intro t v G w hv
    calc qmul (qmul t v) (qmul (qmul (qconj v) G) w)
        = qmul t (qmul v (qmul (qmul (qconj v) G) w)) := assoc _ _ _
      _ = qmul t (qmul (qmul v (qmul (qconj v) G)) w) := by rw [assoc v _ w]
      _ = qmul t (qmul (qmul (qmul v (qconj v)) G) w) := by rw [assoc v (qconj v) G]
      _ = qmul t (qmul G w) := by rw [hv, one]
      _ = qmul (qmul t G) w := (assoc _ _ _).symm
  funext x
  have e1 : stepTo3 ⟨x.x - 1, x.y, x.z⟩ .px = x := by ext <;> simp [stepTo3, headVec]
  have e2 : stepTo3 ⟨x.x + 1, x.y, x.z⟩ .mx = x := by ext <;> simp [stepTo3, headVec]
  have e3 : stepTo3 ⟨x.x, x.y - 1, x.z⟩ .py = x := by ext <;> simp [stepTo3, headVec]
  have e4 : stepTo3 ⟨x.x, x.y + 1, x.z⟩ .my = x := by ext <;> simp [stepTo3, headVec]
  have e5 : stepTo3 ⟨x.x, x.y, x.z - 1⟩ .pz = x := by ext <;> simp [stepTo3, headVec]
  have e6 : stepTo3 ⟨x.x, x.y, x.z + 1⟩ .mz = x := by ext <;> simp [stepTo3, headVec]
  refine Headings6.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e1]
    exact comp _ _ _ _ (hu _)
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e2]
    exact comp _ _ _ _ (hu _)
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e3]
    exact comp _ _ _ _ (hu _)
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e4]
    exact comp _ _ _ _ (hu _)
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e5]
    exact comp _ _ _ _ (hu _)
  · simp only [fieldStepG, rewriteAt, rewriteHops, htab, e6]
    exact comp _ _ _ _ (hu _)

/-- The same for each of the three kinds of record of the rule now on file. -/
theorem rewriting_place_by_place_passes_through_every_record_of_the_rule_on_file_with_a_field
    (u : V3 → Num4) (hu : ∀ x : V3, qmul (u x) (qconj (u x)) = ⟨1, 0, 0, 0⟩)
    (g : V3 → Heading → Num4) (ψ : V3 → Headings6) :
    fieldStepG tableStep3N (rewriteHops u g) (rewriteAt u ψ) =
        rewriteAt u (fieldStepG tableStep3N g ψ) ∧
      fieldStepG tableStep3P (rewriteHops u g) (rewriteAt u ψ) =
        rewriteAt u (fieldStepG tableStep3P g ψ) ∧
      fieldStepG (fun X => X) (rewriteHops u g) (rewriteAt u ψ) =
        rewriteAt u (fieldStepG (fun X => X) g ψ) :=
  ⟨rewriting_place_by_place_passes_through_a_record_with_a_field_on_the_hops tableStep3N
      (fun X v => (a_product_from_the_far_side_passes_through_both_tables X v).1) u hu g ψ,
    rewriting_place_by_place_passes_through_a_record_with_a_field_on_the_hops tableStep3P
      (fun X v => (a_product_from_the_far_side_passes_through_both_tables X v).2) u hu g ψ,
    rewriting_place_by_place_passes_through_a_record_with_a_field_on_the_hops (fun X => X)
      (fun _ _ => rfl) u hu g ψ⟩

/-- With no field, the shift two hops along the middle axis passes through every record. -/
theorem the_shift_two_hops_along_the_middle_axis_passes_through_every_record (ψ : V3 → Headings6) :
    fieldStep3N (fun x => ψ ⟨x.x, x.y + 2, x.z⟩) = (fun x => fieldStep3N ψ ⟨x.x, x.y + 2, x.z⟩) ∧
      fieldStep3P (fun x => ψ ⟨x.x, x.y + 2, x.z⟩) =
        (fun x => fieldStep3P ψ ⟨x.x, x.y + 2, x.z⟩) ∧
      fieldStep3S (fun x => ψ ⟨x.x, x.y + 2, x.z⟩) =
        (fun x => fieldStep3S ψ ⟨x.x, x.y + 2, x.z⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x <;>
    simp only [fieldStep3N, fieldStep3P, fieldStep3S] <;>
    rw [show x.y - 1 + 2 = x.y + 2 - 1 by ring, show x.y + 1 + 2 = x.y + 2 + 1 by ring]

/-- Staying and shifting together keep the weight of every wave only if one of them is absent. -/
theorem staying_and_shifting_keep_the_weight_of_every_wave_only_if_one_of_them_is_absent
    (a1 a2 b1 b2 n : ℤ)
    (h0 : (a1 + b1) ^ 2 + (a2 + b2) ^ 2 = n) (h1 : (a1 - b2) ^ 2 + (a2 + b1) ^ 2 = n)
    (h2 : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = n) :
    (a1 = 0 ∧ a2 = 0) ∨ (b1 = 0 ∧ b2 = 0) := by
  have p1 : a1 * b1 + a2 * b2 = 0 := by nlinarith [h0, h2]
  have p2 : a1 * b2 - a2 * b1 = 0 := by nlinarith [h0, h1, h2]
  have p3 : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) = 0 := by
    have e : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) =
        (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) + (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by
      ring
    rw [e, p1, p2]
    ring
  rcases mul_eq_zero.mp p3 with h | h
  · left
    have ha1 : a1 * a1 = 0 := by nlinarith [mul_self_nonneg a1, mul_self_nonneg a2]
    have ha2 : a2 * a2 = 0 := by nlinarith [mul_self_nonneg a1, mul_self_nonneg a2]
    exact ⟨mul_self_eq_zero.mp ha1, mul_self_eq_zero.mp ha2⟩
  · right
    have hb1 : b1 * b1 = 0 := by nlinarith [mul_self_nonneg b1, mul_self_nonneg b2]
    have hb2 : b2 * b2 = 0 := by nlinarith [mul_self_nonneg b1, mul_self_nonneg b2]
    exact ⟨mul_self_eq_zero.mp hb1, mul_self_eq_zero.mp hb2⟩

end APFPaper6.TurnRule3
