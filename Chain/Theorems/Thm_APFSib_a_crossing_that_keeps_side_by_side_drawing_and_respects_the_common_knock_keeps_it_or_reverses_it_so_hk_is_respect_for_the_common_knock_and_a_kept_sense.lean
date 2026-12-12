/-
APF Foundation Ledger — theorem node (Sib, counting pass 18, 2026-12-11; not gated, not reviewed)
name: APFSib_a_crossing_that_keeps_side_by_side_drawing_and_respects_the_common_knock_keeps_it_or_reverses_it_so_hk_is_respect_for_the_common_knock_and_a_kept_sense
title: A crossing that keeps side-by-side drawing and respects the common knock keeps it or reverses it, so hk is respect for the common knock and a kept sense
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:44 ("proceed"), on MSG 358's next target: hk (record 143, a crossing keeps
 side-by-side drawing and the knock), counted in BASIS 46. Built on the master's crossings definition file and
 row 550 (the circle's end under record 143).
status: PROVED (standard axioms).
statement: (1) An additive crossing on a place's number that sends numbers a common knock relates (z and i z) to
 numbers a common knock relates either keeps the knock (f (i z) = i f z for all z) or reverses it (f (i z) = -i f z
 for all z). (2) So if it also keeps the sense (never reverses the knock where it is nonzero), it keeps the knock:
 hk. (3) Control: the mirror is additive, respects the common knock, and reverses it; it walks back. (4) The circle's
 end with hk replaced by its two parts, for each link.
note: What it does to hk. hk is two things: (a) a crossing respects the common knock, and (b) it keeps the sense.
 (a) reads as call 7 with record 153 said of a link's crossing: numbers a common knock relates are told apart by no
 record (record 153; on the master, readout equivalence by records is equality up to a common phase), so are one
 object (call 7), and a crossing of objects sends one object to one object. That a link's crossing is such a map of
 objects is a reading, not shown here. (b) reads as the sense of i being one label for the whole world (C1), with
 reversal reserved for walking back (hσ, item 3). If the author takes (a) as call 7 and record 153 said of links,
 and (b) as the global label, hk is a theorem of counted items and a label and can leave the count under record
 147; until then it stays, and this file shows only that it splits so.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed
import Theorems.Thm_APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it

set_option autoImplicit false

namespace APFSib.CrossingKeepsTheKnock

open APFOccupant.Crossings

lemma iG_mul (a : GaussianInt) : iG * a = ⟨-a.im, a.re⟩ := by
  ext <;> simp [iG]

lemma iG_pow_cases (k : ℕ) : iG ^ k = 1 ∨ iG ^ k = iG ∨ iG ^ k = -1 ∨ iG ^ k = -iG := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h | h | h <;> rw [h]
    · right; left; simp
    · right; right; left; ext <;> simp [iG]
    · right; right; right; simp
    · left; ext <;> simp [iG]

lemma additive_decomp (f : GaussianInt →+ GaussianInt) (z : GaussianInt) :
    f z = z.re • f 1 + z.im • f iG := by
  have hz : z = z.re • (1 : GaussianInt) + z.im • iG := by
    ext <;> simp [iG]
  conv_lhs => rw [hz]
  rw [map_add, map_zsmul, map_zsmul]

/-- **1. A crossing that keeps side-by-side drawing and sends numbers a common knock relates to numbers a common
knock relates either keeps the knock or reverses it.** -/
theorem a_crossing_that_respects_the_common_knock_keeps_it_or_reverses_it (f : GaussianInt →+ GaussianInt)
    (hph : ∀ z, ∃ k : ℕ, f (iG * z) = iG ^ k * f z) :
    (∀ z, f (iG * z) = iG * f z) ∨ (∀ z, f (iG * z) = -iG * f z) := by
  obtain ⟨k1, h1⟩ := hph 1
  obtain ⟨k2, h2⟩ := hph (1 + iG)
  rw [mul_one] at h1
  have e2 : iG * (1 + iG) = -1 + iG := by ext <;> simp [iG]
  rw [e2, map_add, map_neg, map_add] at h2
  set a := f 1 with ha
  set b := f iG with hb
  have key : b = iG * a ∨ b = -iG * a := by
    rcases iG_pow_cases k1 with u | u | u | u <;> rcases iG_pow_cases k2 with w | w | w | w <;>
      rw [u] at h1 <;> rw [w] at h2 <;> rw [h1] at h2 ⊢ <;>
      simp [Zsqrtd.ext_iff, iG] at h2 ⊢ <;> omega
  rcases key with hk | hk
  · left
    intro z
    rw [additive_decomp f (iG * z), additive_decomp f z, ← ha, ← hb, hk]
    ext <;> (simp [iG]; try ring)
  · right
    intro z
    rw [additive_decomp f (iG * z), additive_decomp f z, ← ha, ← hb, hk]
    ext <;> (simp [iG]; try ring)

/-- **2. So such a crossing that does not reverse the knock keeps it (`hk`).** -/
theorem so_a_crossing_that_respects_the_common_knock_and_keeps_its_sense_keeps_the_knock
    (f : GaussianInt →+ GaussianInt) (hph : ∀ z, ∃ k : ℕ, f (iG * z) = iG ^ k * f z)
    (hsense : ∀ z, f z ≠ 0 → f (iG * z) ≠ -iG * f z) :
    ∀ z, f (iG * z) = iG * f z := by
  rcases a_crossing_that_respects_the_common_knock_keeps_it_or_reverses_it f hph with h | h
  · exact h
  · intro z
    by_cases hz : f z = 0
    · rw [h z, hz, mul_zero, mul_zero]
    · exact absurd (h z) (hsense z hz)

/-- **3. Control: the mirror keeps side-by-side drawing and respects the common knock, and reverses it:** it walks
back, so the sense clause is needed. -/
theorem the_mirror_respects_the_common_knock_and_reverses_it :
    (∀ z : GaussianInt, star (iG * z) = -iG * star z) ∧ star (1 : GaussianInt) ≠ 0 := by
  refine ⟨fun z => ?_, by decide⟩
  ext <;> simp [iG]

/-- **4. The circle's end with `hk` in its two parts:** each link's crossing respects the common knock and keeps its
sense, in place of keeping the knock. -/
theorem the_circles_end_with_hk_in_its_two_parts {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt)
    (hph : ∀ l z, ∃ k : ℕ, cross l (iG * z) = iG ^ k * cross l z)
    (hsense : ∀ l z, cross l z ≠ 0 → cross l (iG * z) ≠ -iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (carried : L → APFOccupant.AnyRings.WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = APFOccupant.AnyRings.numN (carried l) 0) (l₀ : L)
    (hJ3 : APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, false) ≠ 0 ∧
      APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, true) ≠ 0 ∧
      APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, false) ≠
        APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, true) ∧
      APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, false) ≠
        -APFOriented.omult APFOccupant.AnyRings.oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  APFOccupant.J3.the_circles_end_under_record_143 cross
    (fun l => so_a_crossing_that_respects_the_common_knock_and_keeps_its_sense_keeps_the_knock (cross l) (hph l) (hsense l))
    σ hσ carried hread l₀ hJ3

end APFSib.CrossingKeepsTheKnock
