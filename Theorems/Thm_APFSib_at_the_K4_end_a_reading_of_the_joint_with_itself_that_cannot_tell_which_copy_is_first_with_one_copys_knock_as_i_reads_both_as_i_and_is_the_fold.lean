/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_at_the_K4_end_a_reading_of_the_joint_with_itself_that_cannot_tell_which_copy_is_first_with_one_copys_knock_as_i_reads_both_as_i_and_is_the_fold
title: At the K4 end, a reading of the joint with itself that cannot tell which copy is first, with one copy's knock
 read as i, reads both as i and is the fold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 05:59 Pacific: "there is only one occupant... the joint is with itself...". The
 basement as installed: "The raw form of the occupant has one orientation, the same in every occupant: it reads its two
 outputs the same way round." Auditor 204: the installed sentence fixes the order of the occupant's outputs and the hand
 of its own knock. Auditor 206: r3 holds for keeping the same order when reading the same occupant's own outputs.
 Built on row 556 (the raw joint's block, the two knocks, the fold).
status: theorems on supplied definitions (row 556). The exchange of the two copies is the block map that exchanges the
 coordinates ix1 and 1xi. Research under record 196; no count change.
statement: in words. On one block of the raw joint of the occupant with itself:
 1. The exchange of the two copies carries the first copy's knock to the second's.
 2. The fold cannot tell which copy is first.
 3. An additive reading that cannot tell which copy is first, with the first copy's knock read as i, reads the second
    copy's knock as i too.
 4. So it is its value on the unit block times the fold.
 5. A reading that changes sign when the copies are exchanged, with the first copy's knock read as i, is nought.
 6. The conjugate fold tells which copy is first.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace APFSib.JointWithItself

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

/-- 1. The exchange of the two copies carries the first copy's knock to the second's. -/
theorem the_exchange_of_the_copies_carries_the_first_knock_to_the_second (x : Joint) :
    (fun y : Joint => (⟨y.a, y.c, y.b, y.d⟩ : Joint))
      (knockA ((fun y : Joint => (⟨y.a, y.c, y.b, y.d⟩ : Joint)) x)) = knockB x := by
  ext <;> simp [knockA, knockB]

/-- 2. The fold cannot tell which copy is first. -/
theorem the_fold_cannot_tell_which_copy_is_first (x : Joint) : fold ⟨x.a, x.c, x.b, x.d⟩ = fold x := by
  ext <;> simp [fold, add_comm]

/-- 3. A reading that cannot tell which copy is first, with the first copy's knock as i, reads the second's as i. -/
theorem a_reading_blind_to_which_copy_is_first_with_the_first_knock_as_i_reads_the_second_as_i
    (R : Joint → GaussianInt) (hX : ∀ x : Joint, R ⟨x.a, x.c, x.b, x.d⟩ = R x)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (x : Joint) : R (knockB x) = ⟨0, 1⟩ * R x := by
  rw [← the_exchange_of_the_copies_carries_the_first_knock_to_the_second x, hX, h1, hX]

/-- 4. So, if additive, it is its value on the unit block times the fold. -/
theorem a_reading_blind_to_which_copy_is_first_with_the_first_knock_as_i_is_its_unit_value_times_the_fold
    (R : Joint → GaussianInt) (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (hX : ∀ x : Joint, R ⟨x.a, x.c, x.b, x.d⟩ = R x)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (x : Joint) : R x = v0 * fold x := by
  have h2 := a_reading_blind_to_which_copy_is_first_with_the_first_knock_as_i_reads_the_second_as_i R hX h1
  have hv1 : v1 = ⟨0, 1⟩ * v0 := by
    have e := h1 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  have hv2 : v2 = ⟨0, 1⟩ * v0 := by
    have e := h2 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockB] using e
  have hv3 : v3 = ⟨0, 1⟩ * v2 := by
    have e := h1 ⟨0, 0, 1, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  rw [hR, hv3, hv2, hv1]
  ext <;> simp [fold] <;> ring

/-- 5. A reading that changes sign when the copies are exchanged, with the first copy's knock as i, is nought. -/
theorem a_reading_that_changes_sign_under_the_exchange_with_the_first_knock_as_i_is_nought
    (R : Joint → GaussianInt) (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (hX : ∀ x : Joint, R ⟨x.a, x.c, x.b, x.d⟩ = -R x)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (x : Joint) : R x = 0 := by
  have z : ∀ w : GaussianInt, w = -w → w = 0 := by
    intro w hw
    have h1' := congrArg Zsqrtd.re hw
    have h2' := congrArg Zsqrtd.im hw
    simp at h1' h2'
    ext <;> simp <;> omega
  have r0 : R ⟨1, 0, 0, 0⟩ = 0 := z _ (hX ⟨1, 0, 0, 0⟩)
  have r3 : R ⟨0, 0, 0, 1⟩ = 0 := z _ (hX ⟨0, 0, 0, 1⟩)
  have hv0 : v0 = 0 := by
    have e := hR ⟨1, 0, 0, 0⟩
    simp at e
    rw [← e]
    exact r0
  have hv3 : v3 = 0 := by
    have e := hR ⟨0, 0, 0, 1⟩
    simp at e
    rw [← e]
    exact r3
  have hv1 : v1 = ⟨0, 1⟩ * v0 := by
    have e := h1 ⟨1, 0, 0, 0⟩
    simp only [hR] at e
    simpa [knockA] using e
  have hv2 : v2 = -v1 := by
    have e := hX ⟨0, 1, 0, 0⟩
    simp only [hR] at e
    simpa using e
  rw [hR, hv3, hv2, hv1, hv0]
  ring

/-- 6. The conjugate fold tells which copy is first. -/
theorem the_conjugate_fold_tells_which_copy_is_first :
    ∃ x : Joint,
      (⟨(⟨x.a, x.c, x.b, x.d⟩ : Joint).a + (⟨x.a, x.c, x.b, x.d⟩ : Joint).d,
        (⟨x.a, x.c, x.b, x.d⟩ : Joint).b - (⟨x.a, x.c, x.b, x.d⟩ : Joint).c⟩ : GaussianInt) ≠
        ⟨x.a + x.d, x.b - x.c⟩ := by
  refine ⟨⟨0, 1, 0, 0⟩, ?_⟩
  intro h
  have := congrArg Zsqrtd.im h
  simp at this

end APFSib.JointWithItself
