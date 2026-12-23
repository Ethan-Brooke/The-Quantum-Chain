/-
name: APFAuditor_no_first_to_join_holds_exactly_when_both_groupings_of_one_live_unit_turn_by_minus_i
title: No first to join holds exactly when both groupings of one live unit turn by -i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For a nonzero rule that adds and turns with either, on one unit where both groupings are live: which joined first is
    no fact exactly when both groupings are multiplied by -i as all three are turned.
 2. A value on shared labels exists exactly when all names of one label ask for compatible values.
note: Its domain is one Gaussian component. No signed measurement or charge is shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows
import Theorems.Thm_APFAuditor_one_unit_in_all_three_places_turned_at_once_changes_the_two_groupings_alike_exactly_when_the_two_places_turn_alike
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings
import Definitions.Def_APFAuditor_TheTwoGroupingsOfOneUnitTakenThreeTimes

set_option autoImplicit false

namespace Auditor253

open APFSib.Liar APFSib.Joining Auditor251

/-- Use one repeated input. Compare each grouping with itself after turning all
    three copies. These equations do not require gains equal across groupings. -/
theorem atOneUnit (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (nz : ∃ x y, B x y ≠ 0) (t : TurnsTheJoint B)
    (z : GaussianInt) (live : L B z * R B z ≠ 0) :
    NoFirstToJoin B ↔
      L B (i*z) = -(i * L B z) ∧ R B (i*z) = -(i * R B z) := by
  rw [no_first_to_join_says_it_is_the_product B nz t]
  constructor
  · intro k
    have cube : i*i*i = -i := by rw [i_sq, neg_one_mul]
    unfold L R
    constructor
    · rw [k (B _ _) _, k (B z z) z, k (i*z) (i*z), k z z]
      linear_combination (B 1 1)^2 * z^3 * cube
    · rw [k (i*z) _, k z (B z z), k (i*z) (i*z), k z z]
      linear_combination (B 1 1)^2 * z^3 * cube
  · rintro ⟨a,b⟩
    apply fixesProduct B t z live
    · unfold Agrees
      rw [a,b]; ring
    · intro e
      have hi : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this
      have hl : L B z ≠ 0 := fun h => live (by rw [h,zero_mul])
      have twice : (2 : GaussianInt) * (i * L B z) = 0 := by linear_combination a - e
      exact (mul_ne_zero (by decide : (2 : GaussianInt) ≠ 0) (mul_ne_zero hi hl)) twice

/-- If the one unit means coincident labels, injectivity is unnecessary.
    A common point on the supplied marks exists exactly when all aliases
    request compatible values. Still a potential state only. -/
theorem compatiblePoint {X D M : Type*} [Fintype M] [DecidableEq D] (reads : D → X → Bool)
    (B02 : ∀ (F : Finset D) (f : D → Bool), ∃ x, ∀ d ∈ F, reads d x = f d)
    (mark : Fin 3 × M → D) (point : M → Bool) :
    (∃ x, ∀ o m, reads (mark (o,m)) x = point m) ↔
      ∀ p q, mark p = mark q → point p.2 = point q.2 := by
  classical
  constructor
  · rintro ⟨x,h⟩ ⟨o,m⟩ ⟨p,n⟩ he
    exact (h o m).symm.trans ((congrArg (fun d => reads d x) he).trans (h p n))
  · intro compat
    obtain ⟨x, hx⟩ := B02 (Finset.univ.image mark)
      (fun d => if h : ∃ p, mark p = d then point (Classical.choose h).2 else true)
    refine ⟨x, fun o m => ?_⟩
    have e : ∃ p, mark p = mark (o,m) := ⟨_, rfl⟩
    rw [hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), dif_pos e]
    exact compat _ (o,m) (Classical.choose_spec e)

end Auditor253
