/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_first_home_pair_write_after_the_two_native_flights_places_every_corner_on_its_integer_axis
title: The original aligned pair write restores the integer axes after both incoming flights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original two-way home-return scalar, the original pair making, and the all-word corner theorem in Seeker 126.
status: Both original raw preparations on the specified incoming field.
statement: The original home pair making removes the diagonal sector after any two native flights and common knocks, placing its whole resulting field under the original all-word integer-axis restriction.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_native_prewrite_flights_from_the_original_pair_have_one_scalar_at_the_common_home
import Theorems.Thm_APFSeeker_the_original_fields_masks_and_two_ticks_preserve_the_corner_axes

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne APFOne.CornerScalar
open APFOne.TicksBeforePair (site)
open Seeker.Phase126 (Valid axis band height)

namespace Seeker.Pre128

theorem writeGrade {b F} (s : Shape b 0 0 F) :
    ∃ t, Valid t (madePairF site false F) := by
  obtain ⟨⟨a,c⟩,h,eq⟩ := home s
  unfold madePairF
  rw [eq]
  rcases h with ha | hc
  · refine ⟨0,Phase126.single _ _ _ _ ?_⟩
    change axis true _
    change a = 0 at ha
    cases b <;> simp [ha,axis,gainPair,joint,num,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  · refine ⟨2,Phase126.single _ _ _ _ ?_⟩
    change axis false _
    change c = 0 at hc
    cases b <;> simp [hc,axis,gainPair,joint,num,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]

end Seeker.Pre128
