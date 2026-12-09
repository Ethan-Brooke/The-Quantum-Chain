/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_with_a_field_that_reads_the_same_two_hops_on_along_the_middle_axis_the_shift_passes_through_every_record
title: With a field on the hops that reads the same two hops on along the middle axis, the shift two hops along the middle axis passes through a record of any kind
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 15:58 HST, to this seat's question "Shall I test next how the hand
 count changes when a field pushes along the axis it circles?": "Yes". A direction; no ruling.
 Def_APFPaper6_AFieldOnTheHops (pass 123).
 Thm_APFPaper6_a_field_on_the_hops_rewriting_place_by_place_and_what_can_turn_one_hand (pass 123),
 where the same is typed for the rule with no field.
consumes_inputs: none.
statement: on the grid world's own data with three directions.
 (the_shift_two_hops_along_the_middle_axis_passes_through_a_record_with_a_field_that_reads_the_same_two_hops_on)
 for any table, and any field on the hops whose number for a hop is the number for the hop two places
 on along the middle axis with the same heading: the record with that field on the pattern moved two
 hops along the middle axis is that record on the pattern, moved two hops along the middle axis.
reading: a field can be written so that it reads the same two hops on along the middle axis when its
 round trips lie in the plane of the first and the last axis, and when it is a push along the middle
 axis that is the same at every place. With such a field the shift the hand count is made of still
 passes through every record. That is the typed part of pass 123's machine finding and of the setting
 of pass 124.
not_claimed: that every field with round trips only in that plane can be so written: by hand. The
 one-way waves of pass 124 and their number: by machine only. That the hand count changes at the known
 rate for things in number: nothing here is for two things. A chance. Born.
-/
import Definitions.Def_APFPaper6_AFieldOnTheHops

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- With a field that reads the same two hops on along the middle axis, the shift two hops along the
middle axis passes through a record of any kind. -/
theorem the_shift_two_hops_along_the_middle_axis_passes_through_a_record_with_a_field_that_reads_the_same_two_hops_on
    (tab : Headings6 → Headings6) (g : V3 → Heading → Num4)
    (hg : ∀ (x : V3) (h : Heading), g ⟨x.x, x.y + 2, x.z⟩ h = g x h) (ψ : V3 → Headings6) :
    fieldStepG tab g (fun x => ψ ⟨x.x, x.y + 2, x.z⟩) =
      fun x => fieldStepG tab g ψ ⟨x.x, x.y + 2, x.z⟩ := by
  funext x
  have a1 : ∀ h, g ⟨x.x - 1, x.y + 2, x.z⟩ h = g ⟨x.x - 1, x.y, x.z⟩ h :=
    fun h => hg ⟨x.x - 1, x.y, x.z⟩ h
  have a2 : ∀ h, g ⟨x.x + 1, x.y + 2, x.z⟩ h = g ⟨x.x + 1, x.y, x.z⟩ h :=
    fun h => hg ⟨x.x + 1, x.y, x.z⟩ h
  have a3 : ∀ h, g ⟨x.x, x.y - 1 + 2, x.z⟩ h = g ⟨x.x, x.y - 1, x.z⟩ h :=
    fun h => hg ⟨x.x, x.y - 1, x.z⟩ h
  have a4 : ∀ h, g ⟨x.x, x.y + 1 + 2, x.z⟩ h = g ⟨x.x, x.y + 1, x.z⟩ h :=
    fun h => hg ⟨x.x, x.y + 1, x.z⟩ h
  have a5 : ∀ h, g ⟨x.x, x.y + 2, x.z - 1⟩ h = g ⟨x.x, x.y, x.z - 1⟩ h :=
    fun h => hg ⟨x.x, x.y, x.z - 1⟩ h
  have a6 : ∀ h, g ⟨x.x, x.y + 2, x.z + 1⟩ h = g ⟨x.x, x.y, x.z + 1⟩ h :=
    fun h => hg ⟨x.x, x.y, x.z + 1⟩ h
  simp only [fieldStepG]
  rw [show x.y + 2 - 1 = x.y - 1 + 2 by ring, show x.y + 2 + 1 = x.y + 1 + 2 by ring]
  rw [a1, a2, a3, a4, a5, a6]

end APFPaper6.TurnRule3
