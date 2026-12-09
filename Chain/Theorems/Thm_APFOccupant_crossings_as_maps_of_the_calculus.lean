/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 8, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed)
name: APFOccupant_crossings_as_maps_of_the_calculus
title: A crossing that keeps side-by-side drawing and the knock is multiplication by its link's number; a run is its
 crossings done in order, so its number is its links' product; a walk back that is a map of the calculus changing
 something carries the mirror; with the turn named, the circle's end holds with no premise of calls 22 and 29
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 8 (MSG 281), package sha256
 7502cfe7f1d7dbba1627472fc81885387134f3eb802affaff034150983b3bdc6, file sha256 65b4957b13a94c5e95c2dfe755abbc5421040f191936f97b7526210c3d093e87; the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master. The reading of hk
 (a crossing keeps side-by-side drawing and the knock) is ruled in record 143.
status: PROVED, on the named hypotheses.
statement: in words.
 1. An additive map of the Gaussian integers that commutes with times i is multiplication by its value at one.
 2. A run's map is its crossings done in order; its number (its map at one) has number one for the empty run and is
    the product of its first crossing's number and the rest's.
 3. Where walking a link back is the forward crossing seen through a map of the calculus that changes something,
    the walked-back number is the mirror of the forward one.
 4. The circle's end of record (row 531), with hnil, hcons and hback supplied by 2 and 3, and hturn by the turn
    named as the number against its mirror.
note: What is left of calls 22 and 29: (a) a crossing keeps side-by-side drawing (additive) and the knock (commutes
 with times i); (b) walking back is a map of the calculus that changes something. Read for the author: (a) as the
 basement's side-by-side sentence and ruling A (what is at a place is the same everywhere, so the knock is the same
 knock on either side of a link), said of crossings; (b) as one sentence. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed
import Theorems.Thm_APFOccupant_the_circles_end_with_a_link_read_as_the_number_of_the_ways_it_carries_call_8s_reading_said_of_links_as_ruled_in_record_141
import Theorems.Thm_APFOccupant_the_occupants_calculus_tested_the_unit_ways_meet_it_its_tally_reads_only_oriented_multiplicity_runs_compose_and_the_only_walk_back_other_than_none_is_the_mirror

set_option autoImplicit false

namespace APFOccupant.Crossings

open APFOccupant.AnyRings

/-- **1. An additive map that commutes with times `i` is multiplication by its value at one.** -/
theorem keeps_drawing_and_knock_is_multiplication (f : GaussianInt →+ GaussianInt)
    (hk : ∀ z, f (iG * z) = iG * f z) (z : GaussianInt) : f z = f 1 * z := by
  have hz : z = z.re • (1 : GaussianInt) + z.im • iG := by
    ext <;> simp [iG]
  have hi : f iG = iG * f 1 := by simpa using hk 1
  rw [hz, map_add, map_zsmul, map_zsmul, hi]
  simp only [zsmul_eq_mul]
  ext <;> simp [iG] <;> ring

/-- Under 1 and a walk back by a ring map, every hop's map is multiplication by the hop's number. -/
theorem hop_is_multiplication {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (hk : ∀ l z, cross l (iG * z) = iG * cross l z) (σ : GaussianInt →+* GaussianInt) (h : L × Bool)
    (z : GaussianInt) : hopMap cross σ h z = hopMap cross σ h 1 * z := by
  unfold hopMap
  split_ifs
  · exact keeps_drawing_and_knock_is_multiplication _ (hk _) z
  · have hσσ : ∀ x, σ (σ x) = x := by
      rcases APFOccupant.Test.a_walk_back_is_no_change_or_the_mirror σ with h' | h'
      · intro x; rw [h', h']
      · intro x; rw [h', h']; exact star_star x
    simp only [map_one]
    rw [keeps_drawing_and_knock_is_multiplication _ (hk _) (σ z), map_mul, hσσ]

/-- **2a. The empty run's number is one.** -/
theorem the_empty_runs_number_is_one {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (σ : GaussianInt →+* GaussianInt) : runNum cross σ ([] : List (L × Bool)) = 1 := rfl

/-- **2b. A run's number is its first hop's number times the rest's: its links' product.** -/
theorem a_runs_number_is_its_links_product {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (hk : ∀ l z, cross l (iG * z) = iG * cross l z) (σ : GaussianInt →+* GaussianInt) (h : L × Bool)
    (w : List (L × Bool)) : runNum cross σ (h :: w) = runNum cross σ [h] * runNum cross σ w := by
  simp only [runNum, runMap, Function.comp, id]
  exact hop_is_multiplication cross hk σ h _

/-- **3. Where walking back is a map of the calculus that changes something, it carries the mirror.** -/
theorem walking_back_carries_the_mirror {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (l : L) :
    runNum cross σ [(l, false)] = star (runNum cross σ [(l, true)]) := by
  have hm := APFOccupant.Test.a_walk_back_that_changes_something_is_the_mirror σ hσ
  simp [runNum, runMap, hopMap, hm]

theorem a_numbers_turn_times_its_mirror_is_the_number (z : GaussianInt) :
    (turnOf z : ℂ) * ((star z : GaussianInt) : ℂ) = ((z : GaussianInt) : ℂ) := by
  unfold turnOf
  have hs : ((star z : GaussianInt) : ℂ) = (starRingEnd ℂ) (z : ℂ) := by simp
  split_ifs with h
  · have : (starRingEnd ℂ) (z : ℂ) = 0 := by rw [h, map_zero]
    rw [hs, this, h]; simp
  · rw [Circle.coe_inv, hs]
    change ((starRingEnd ℂ) (z : ℂ) / (z : ℂ))⁻¹ * _ = _
    have hc : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by simpa using h
    field_simp

/-- **4. The circle's end with crossings as maps of the calculus.** Premises: a crossing keeps side-by-side drawing
and the knock (`hk`); walking back is a map of the calculus that changes something (`hσ`); a link is read as the
number of the ways it carries (`hread`, call 8 as in record 141); some link carries the working three (`hcarry`,
call 30). No premise of call 22 or call 29: the product and the mirror are theorems, the turn a name. -/
theorem the_circles_end_with_crossings_as_maps_of_the_calculus {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L) (hcarry : carried l₀ = threeWays) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  APFOccupant.LinkRead.the_circles_end_with_the_link_read_by_the_reading (runNum cross σ) _ carried
    (the_empty_runs_number_is_one cross σ) (a_runs_number_is_its_links_product cross hk σ)
    (walking_back_carries_the_mirror cross σ hσ) (fun l => by simp [runNum, runMap, hopMap, hread])
    l₀ hcarry (fun w => a_numbers_turn_times_its_mirror_is_the_number _)

/-- **5. A world meets every premise of 4:** one link, crossing by multiplication by 1 + 3i, walking back by the mirror. -/
theorem a_world_meets_the_crossings_end :
    ∃ (cross : Unit → GaussianInt →+ GaussianInt) (σ : GaussianInt →+* GaussianInt) (carried : Unit → WayN 1 → ℤ),
      (∀ l z, cross l (iG * z) = iG * cross l z) ∧ (∃ z, σ z ≠ z) ∧
      (∀ l, cross l 1 = numN (carried l) 0) ∧ carried () = threeWays := by
  refine ⟨fun _ => AddMonoidHom.mulLeft (numN threeWays 0), starRingEnd _, fun _ => threeWays, ?_, ?_, ?_, rfl⟩
  · intro l z; simp [mul_left_comm]
  · exact ⟨iG, by decide⟩
  · intro l; simp

end APFOccupant.Crossings
