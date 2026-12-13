/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_minimal_96_ways_of_the_signed_crossing_cannot_be_96_single_relay_paths
title: The minimum original way count differs from the minimum single-path count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Original B06 two-way relay, original numN_parts, and Paper 24 Supplement v1.5.
statement: Proves sharp 96-way and 128-axis lower bounds for the signed crossing.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false
namespace Seeker.CrossingTerms134
open APFOccupant.AnyRings

/-- Every nonnegative original way presentation of this gain contains the
same 32 FT and 64 TT after cancellation. Equality at mass 96 permits nothing else. -/
theorem wayMinimum {n : ℕ} (k : Fin n) (t : WayN n → ℤ)
    (pos : ∀ v, 0 ≤ t v) (gain : numN t k = ⟨-32,-96⟩) :
    t (k,false,true) = 32 + t (k,true,false) ∧
    t (k,true,true) = 64 + t (k,false,false) ∧
    96 ≤ t (k,false,false) + t (k,false,true) + t (k,true,false) + t (k,true,true) ∧
    (t (k,false,false) + t (k,false,true) + t (k,true,false) + t (k,true,true) = 96 ↔
      t (k,false,false) = 0 ∧ t (k,true,false) = 0) := by
  obtain ⟨r,i⟩ := numN_parts t k
  rw [gain] at r i
  change (-32 : ℤ) = _ at r
  change (-96 : ℤ) = _ at i
  have p := pos (k,false,false)
  have q := pos (k,true,false)
  omega

/-- Each elementary path contributes exactly one axial unit, so a collection
of only 96 such terms cannot give this gain. Replacing two opposite terms by
their cancellation still leaves at least 128 axial units in any presentation. -/
theorem pathMinimum (posR posI negR negI : ℕ)
    (r : (posR : ℤ) - negR = -32) (i : (posI : ℤ) - negI = -96) :
    128 ≤ posR + posI + negR + negI ∧
    (posR + posI + negR + negI = 128 ↔ posR = 0 ∧ posI = 0) := by
  omega
end Seeker.CrossingTerms134
