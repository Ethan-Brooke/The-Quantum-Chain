/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_second_part_is_the_rate
title: The numbers at a place are the whole-number carrier; and on a wave, one record straight on turns the numbers on the two headings of the first axis opposite ways, so the first part of each changes by the wave's turn times its second part, with opposite signs
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_PlaceAsCarrier (pass 81); Def_APFPaper6_ThereAndBack (the record straight on, pass
 75); Def_APFPaper5_K3_CarrierOverNumbers. The author's "Excellent. Proceed." of 2026-11-19 19:25 HST, to
 this seat's item 3: "under one record the change in a component's first part is the turn times its
 second part, with opposite sign on the two headings".
consumes_inputs: none.
statement: (the_weight_at_a_place_is_the_whole_number_cost) the weight of a place's two-part number is
 the whole-number cross term of its four parts with themselves.
 (the_numbers_at_a_place_are_the_whole_number_carrier) every point of the whole-number carrier is the
 number of a place, and is read as real coordinates the same way either route.
 (a_turn_is_undone_by_its_conjugate) a number multiplied on the far side by u and then by u's conjugate
 is the number times the weight of u. (a_record_straight_on_turns_the_two_headings_opposite_ways) take
 a field in which a step along the first axis multiplies every number on the far side by u: a wave
 along the first axis. After one record straight on, the number on the heading with the wave, times u,
 is the number that was there; the number on the other heading is the number that was there, times u.
 (the_second_part_is_the_rate_with_opposite_signs_on_the_two_headings) let u have plain part c and
 first part s, the number on the heading with the wave be a and b, and the number on the other heading
 be C and D. Then c squared and s squared, times the new first part on the one heading, less c times a,
 is s times b; and the new first part on the other heading, less c times C, is minus s times D.
reading: the K layer reads each component's second coordinate as its rate. On a wave that is what it
 is, in units of the wave's turn a record: the first part changes by the turn times the second part.
 The two components change opposite ways, because the two headings hop opposite ways; in the K layer's
 words a record straight on is a turn of one component against the other, not a common turn.
not_claimed: that there is a rate where there is no wave and no turn in place: a number at rest with
 nothing turning it has no rate. That the K layer's FIRST-ORDER clause holds of the grid world. Any wave
 of a set length built in Lean: the wave is a hypothesis on the field. Any declared input.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Definitions.Def_APFPaper5_K3_CarrierOverNumbers
import Theorems.Thm_APFPaper5_K3_the_carrier_in_whole_numbers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

open APFPaper5.K3 (coordCrossOver coordQuarterOver castCoords)

theorem the_weight_at_a_place_is_the_whole_number_cost (a b c d : ℤ) :
    h6weight (onFirstAxis a b c d) = coordCrossOver (a, b, c, d) (a, b, c, d) := by
  simp only [h6weight, weight, onFirstAxis, coordCrossOver]
  ring

theorem the_numbers_at_a_place_are_the_whole_number_carrier (v : ℤ × ℤ × ℤ × ℤ) :
    ∃ a b c d : ℤ, v = (a, b, c, d) ∧ coordsOf a b c d = castCoords v :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, rfl, rfl⟩

theorem a_turn_is_undone_by_its_conjugate (q u : Num4) :
    qmul (qmul q u) (qconj u) = nscale (weight u) q := by
  ext <;> simp only [qmul, qconj, nscale, weight] <;> ring

theorem a_record_straight_on_turns_the_two_headings_opposite_ways (ψ : V3 → Headings6) (u : Num4)
    (hw : ∀ p : V3, ψ ⟨p.x + 1, p.y, p.z⟩ = h6rmul (ψ p) u) (p : V3) :
    qmul (fieldStep3S ψ p).px u = (ψ p).px ∧ (fieldStep3S ψ p).mx = qmul (ψ p).mx u := by
  constructor
  · have h := hw ⟨p.x - 1, p.y, p.z⟩
    have e : (⟨p.x - 1 + 1, p.y, p.z⟩ : V3) = p := by ext <;> simp
    rw [e] at h
    simp only [fieldStep3S]
    rw [h]
    rfl
  · have h := hw p
    simp only [fieldStep3S]
    rw [h]
    rfl

theorem the_second_part_is_the_rate_with_opposite_signs_on_the_two_headings (ψ : V3 → Headings6)
    (c s a b C D : ℤ)
    (hw : ∀ p : V3, ψ ⟨p.x + 1, p.y, p.z⟩ = h6rmul (ψ p) ⟨c, s, 0, 0⟩) (p : V3)
    (hp : (ψ p).px = ⟨a, b, 0, 0⟩) (hm : (ψ p).mx = ⟨0, 0, C, -D⟩) :
    (c ^ 2 + s ^ 2) * (fieldStep3S ψ p).px.r - c * a = s * b ∧
      (fieldStep3S ψ p).mx.y - c * C = -(s * D) := by
  obtain ⟨h1, h2⟩ := a_record_straight_on_turns_the_two_headings_opposite_ways ψ ⟨c, s, 0, 0⟩ hw p
  constructor
  · have h3 := a_turn_is_undone_by_its_conjugate (fieldStep3S ψ p).px ⟨c, s, 0, 0⟩
    rw [h1, hp] at h3
    have h4 := congrArg Num4.r h3
    simp only [qmul, qconj, nscale, weight] at h4
    linarith
  · rw [h2, hm]
    simp only [qmul]
    ring

end APFPaper6.TurnRule3
