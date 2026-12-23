/-
name: APFVoid_for_an_additive_reading_where_doubling_cancels_two_reached_rests_read_as_nought_exactly_when_the_two_members_turns_read_alike_everywhere
title: For an additive reading where doubling cancels, two reached rests read as nought exactly when the two members' turns read alike everywhere
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mixedForm, residualRange: the rests of the mixed sum, over whole arrays, are just the arrays whose product reading is nought.
 2. fourWitnesses: the sixteen settings give four rests.
 3. twoChecks: let a reading add, into a group where x + x = 0 only for x = 0. It reads the rests at two named settings as nought exactly when it reads
    the two single turns alike on every whole array.
note: Void: what obliges the joint's reading to cancel both is not found, and P10 stays counted. The two-port criterion is Auditor 232 and 233's. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ARestOfTheMixedSumAsAnArrayAndTheRestAtEachSignSetting
import Theorems.Thm_APFVoid_against_the_same_opposing_reference_the_repeated_sum_leaves_nothing_and_the_mixed_sum_leaves_a_rest_of_squared_size_eight
import Definitions.Def_APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft

set_option autoImplicit false

namespace Astra.Cancel316

open APFSib.JointSheets Seeker.Keep233 Seeker.Self232 Seeker.Sheet222 Seeker.Knock132 Seeker.Meet317

theorem mixedForm (A : JointM) :
    residual true A = tile (A 1 0 - A 0 1) (A 0 0 + A 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [residual,APFSib.TwoSums.turned,knockFirst,knockSecond,tile] <;> omega

-- On *integer* arrays the range is the full kernel. Held signs give a smaller set.

theorem residualRange (M : JointM) :
    (∃ A, residual true A = M) ↔ productReading M = 0 := by
  refine ⟨?_,?_⟩
  · rintro ⟨A,rfl⟩
    exact productZero true A
  · intro h
    have re := congrArg Zsqrtd.re h
    have im := congrArg Zsqrtd.im h
    refine ⟨!![M 0 1,0;M 0 0,0],?_⟩
    rw [mixedForm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [productReading,tile] at re im ⊢ <;> omega

theorem fourWitnesses (u v : Signs) :
    offerDiff u v = tile 2 0 ∨ offerDiff u v = tile (-2) 0 ∨
    offerDiff u v = tile 0 2 ∨ offerDiff u v = tile 0 (-2) := by
  revert u v; decide

private theorem generators :
    offerDiff (true,true) (true,false) = tile 1 0 + tile 1 0 ∧
    offerDiff (true,true) (true,true) = tile 0 1 + tile 0 1 := by decide

private theorem expand (u v : ℤ) :
    tile u v = u • tile 1 0 + v • tile 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tile]

/-- For an additive reader that can cancel doubling, exactly two reached checks
suffice for equality of its two turn readings on *every* integer joint. -/
theorem twoChecks {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (cancelDouble : ∀ x : G, x+x=0 → x=0) :
    (R (offerDiff (true,true) (true,false))=0 ∧ R (offerDiff (true,true) (true,true))=0) ↔
    ∀ A, R (knockSecond A) = R (knockFirst A) := by
  constructor
  · rintro ⟨e,f⟩ A
    rw [generators.1,map_add] at e
    rw [generators.2,map_add] at f
    have zero : R (residual true A) = 0 := by
      rw [mixedForm,expand,map_add,map_zsmul,map_zsmul,cancelDouble _ e,cancelDouble _ f]
      simp
    change R (knockSecond A - knockFirst A) = 0 at zero
    rwa [map_sub,sub_eq_zero] at zero
  · intro h
    constructor <;> unfold offerDiff residual <;>
      change R (knockSecond _ - knockFirst _) = 0 <;> rw [map_sub,h,sub_self]

end Astra.Cancel316
