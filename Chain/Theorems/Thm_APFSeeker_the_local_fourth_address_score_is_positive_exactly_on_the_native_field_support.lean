/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_local_fourth_address_score_is_positive_exactly_on_the_native_field_support
title: The positive second-way making reads the supported part of the incoming joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 37 Supplement v0.17, the two-way native field and the established four-corner effect at a place.
status: On an original joint at a fixed pair of positions. The score is the totalized algebraic share.
statement: The existing matrix of the positive second-way making acts on the original joint, and its score is positive exactly when the making has support there.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.Place Matrix

namespace Seeker.Field121

/-- The native second-way projection uses the identical matrix whose score is read. -/
theorem localInterface : IsEffectM (makingM false true) ∧
    makingM false true ∈ fragmentsAtAPlace ∧
    ∀ J : Joint2, toC (gainSecond true J) = makingM false true *ᵥ toC J :=
  ⟨each_making_is_an_effect false true, making_mem false true, toC_gainSecond true⟩

/-- The numerator and denominator are the weights of the actual projected and incoming joints. -/
theorem localShare (J : Joint2) :
    stateAt (toC J) (makingM false true) =
      (jweight (gainSecond true J) : ℝ) / (jweight J : ℝ) := by
  simp only [stateAt, the_score_of_what_a_making_leaves, ← jweight_eq_wform, gained]

private theorem projectedWeight (J : Joint2) :
    0 < jweight (gainSecond true J) ↔ secondOpen true J := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := J
  change 0 < (a^2+b^2+0^2+0^2)+(e^2+f^2+0^2+0^2) ↔
    (a ≠ 0 ∨ b ≠ 0) ∨ e ≠ 0 ∨ f ≠ 0
  constructor
  · intro positive
    by_contra closed
    simp only [not_or, not_not] at closed
    obtain ⟨⟨ha,hb⟩,he,hf⟩ := closed
    simp [ha,hb,he,hf] at positive
  · rintro ((hpos|hpos)|(hpos|hpos)) <;>
      nlinarith only [sq_pos_iff.mpr hpos, sq_nonneg a, sq_nonneg b, sq_nonneg e, sq_nonneg f]

theorem localNonneg (J : Joint2) : 0 ≤ stateAt (toC J) (makingM false true) :=
  div_nonneg ((each_making_is_an_effect false true (toC J)).1)
    (the_weight_form_of_a_thing_with_itself_is_never_below_nought _)

/-- A zero joint also has score zero by the total division in stateAt. -/
theorem localPositive (J : Joint2) :
    0 < stateAt (toC J) (makingM false true) ↔ secondOpen true J := by
  have bound := each_making_is_an_effect false true (toC J)
  have num : 0 < wform (toC J) (makingM false true *ᵥ toC J) ↔ secondOpen true J := by
    rw [the_score_of_what_a_making_leaves]
    exact_mod_cast projectedWeight J
  rw [stateAt, div_pos_iff]
  constructor
  · rintro (⟨pos,_⟩ | ⟨neg,_⟩)
    · exact num.mp pos
    · exact False.elim ((not_lt_of_ge bound.1) neg)
  · intro h
    have pos := num.mpr h
    exact Or.inl ⟨pos, pos.trans_le bound.2⟩

theorem localZero (J : Joint2) :
    stateAt (toC J) (makingM false true) = 0 ↔ ¬ secondOpen true J := by
  rw [← localPositive J, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (localNonneg J)⟩

end Seeker.Field121
