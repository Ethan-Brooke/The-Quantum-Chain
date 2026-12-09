/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_record_carries_a_wave_of_a_set_length_to_a_wave_of_the_same_length
title: With no field on the hops, a record whose table lets a product from the far side pass through carries a wave of a set length to a wave with the same three multipliers; so does each kind of record of the rule on file, and so does a cycle of its six records; and a pattern that is the same at every place is a wave with every multiplier one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:18 HST: "complete steps 1-5". A direction; no ruling.
 Def_APFPaper6_AWaveOfASetLength (this pass), SUPPLIED. Thm_APFPaper6_a_field_on_the_hops_rewriting_
 place_by_place_and_what_can_turn_one_hand (pass 123), where a product from the far side passes
 through both corner tables. The records of the rule on file, in the order of pass 76: onto the
 next axis, onto the next, straight on, onto the axis before, onto the axis before, straight on.
consumes_inputs: none.
statement: for a table tab that lets every product from the far side pass through it, three numbers
 wx, wy, wz and a pattern ψ.
 (a_record_with_no_field_carries_a_wave_to_a_wave_of_the_same_length) if ψ is a wave with the
 multipliers wx, wy, wz, then one record with the table tab and one on every hop, done to ψ, is a
 wave with the same multipliers.
 (each_kind_of_record_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length) that holds
 with the table onto the next axis, with the table onto the axis before, and with the table that
 changes nothing.
 (a_cycle_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length) it holds of the six
 records done in turn.
 (a_pattern_that_is_the_same_at_every_place_is_a_wave_with_every_multiplier_one).
reading: this is a wave of a set length in Lean, and the first thing about it: the rule does not
 mix wave lengths. What a record does to a wave is then a matter of what it does at one place.
not_claimed: what a record does to a wave at one place: the turn of a wave in a record or a cycle,
 its rate, the long waves and the hands are still by hand and by machine. Anything with a field on
 the hops other than one on every hop. That the multipliers have size one. That the rule on file is
 the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_AWaveOfASetLength
import Theorems.Thm_APFPaper6_a_field_on_the_hops_rewriting_place_by_place_and_what_can_turn_one_hand

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_record_with_no_field_carries_a_wave_to_a_wave_of_the_same_length
    (tab : Headings6 → Headings6) (htab : ∀ (X : Headings6) (v : Num4), tab (h6rmul X v) = h6rmul (tab X) v)
    (wx wy wz : Num4) (ψ : V3 → Headings6) (hψ : IsWave wx wy wz ψ) :
    IsWave wx wy wz (fieldStepG tab oneOnEveryHop ψ) := by
  obtain ⟨hx, hy, hz⟩ := hψ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have e1 : ψ ⟨x.x + 1 - 1, x.y, x.z⟩ = h6rmul (ψ ⟨x.x - 1, x.y, x.z⟩) wx := by
      rw [show x.x + 1 - 1 = x.x - 1 + 1 by ring]; exact hx ⟨x.x - 1, x.y, x.z⟩
    have e2 := hx ⟨x.x + 1, x.y, x.z⟩
    have e3 := hx ⟨x.x, x.y - 1, x.z⟩
    have e4 := hx ⟨x.x, x.y + 1, x.z⟩
    have e5 := hx ⟨x.x, x.y, x.z - 1⟩
    have e6 := hx ⟨x.x, x.y, x.z + 1⟩
    simp only at e2 e3 e4 e5 e6
    simp only [fieldStepG, oneOnEveryHop]
    rw [e1, e2, e3, e4, e5, e6]
    simp only [htab]
    ext <;> simp only [h6rmul, qmul] <;> ring
  · have e3 : ψ ⟨x.x, x.y + 1 - 1, x.z⟩ = h6rmul (ψ ⟨x.x, x.y - 1, x.z⟩) wy := by
      rw [show x.y + 1 - 1 = x.y - 1 + 1 by ring]; exact hy ⟨x.x, x.y - 1, x.z⟩
    have e1 := hy ⟨x.x - 1, x.y, x.z⟩
    have e2 := hy ⟨x.x + 1, x.y, x.z⟩
    have e4 := hy ⟨x.x, x.y + 1, x.z⟩
    have e5 := hy ⟨x.x, x.y, x.z - 1⟩
    have e6 := hy ⟨x.x, x.y, x.z + 1⟩
    simp only at e1 e2 e4 e5 e6
    simp only [fieldStepG, oneOnEveryHop]
    rw [e1, e2, e3, e4, e5, e6]
    simp only [htab]
    ext <;> simp only [h6rmul, qmul] <;> ring
  · have e5 : ψ ⟨x.x, x.y, x.z + 1 - 1⟩ = h6rmul (ψ ⟨x.x, x.y, x.z - 1⟩) wz := by
      rw [show x.z + 1 - 1 = x.z - 1 + 1 by ring]; exact hz ⟨x.x, x.y, x.z - 1⟩
    have e1 := hz ⟨x.x - 1, x.y, x.z⟩
    have e2 := hz ⟨x.x + 1, x.y, x.z⟩
    have e3 := hz ⟨x.x, x.y - 1, x.z⟩
    have e4 := hz ⟨x.x, x.y + 1, x.z⟩
    have e6 := hz ⟨x.x, x.y, x.z + 1⟩
    simp only at e1 e2 e3 e4 e6
    simp only [fieldStepG, oneOnEveryHop]
    rw [e1, e2, e3, e4, e5, e6]
    simp only [htab]
    ext <;> simp only [h6rmul, qmul] <;> ring

theorem each_kind_of_record_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length
    (wx wy wz : Num4) (ψ : V3 → Headings6) (hψ : IsWave wx wy wz ψ) :
    IsWave wx wy wz (fieldStepG tableStep3N oneOnEveryHop ψ) ∧
      IsWave wx wy wz (fieldStepG tableStep3P oneOnEveryHop ψ) ∧
      IsWave wx wy wz (fieldStepG (fun X => X) oneOnEveryHop ψ) :=
  ⟨a_record_with_no_field_carries_a_wave_to_a_wave_of_the_same_length tableStep3N
      (fun X v => (a_product_from_the_far_side_passes_through_both_tables X v).1) wx wy wz ψ hψ,
    a_record_with_no_field_carries_a_wave_to_a_wave_of_the_same_length tableStep3P
      (fun X v => (a_product_from_the_far_side_passes_through_both_tables X v).2) wx wy wz ψ hψ,
    a_record_with_no_field_carries_a_wave_to_a_wave_of_the_same_length (fun X => X)
      (fun _ _ => rfl) wx wy wz ψ hψ⟩

theorem a_cycle_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length
    (wx wy wz : Num4) (ψ : V3 → Headings6) (hψ : IsWave wx wy wz ψ) :
    IsWave wx wy wz
      (fieldStepG (fun X => X) oneOnEveryHop (fieldStepG tableStep3P oneOnEveryHop
        (fieldStepG tableStep3P oneOnEveryHop (fieldStepG (fun X => X) oneOnEveryHop
          (fieldStepG tableStep3N oneOnEveryHop (fieldStepG tableStep3N oneOnEveryHop ψ)))))) := by
  have n := fun φ h => (each_kind_of_record_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length wx wy wz φ h).1
  have p := fun φ h => (each_kind_of_record_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length wx wy wz φ h).2.1
  have s := fun φ h => (each_kind_of_record_of_the_rule_on_file_carries_a_wave_to_a_wave_of_the_same_length wx wy wz φ h).2.2
  exact s _ (p _ (p _ (s _ (n _ (n _ hψ)))))

theorem a_pattern_that_is_the_same_at_every_place_is_a_wave_with_every_multiplier_one (X : Headings6) :
    IsWave ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (fun _ => X) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> (ext <;> simp only [h6rmul, qmul] <;> ring)

end APFPaper6.TurnRule3
