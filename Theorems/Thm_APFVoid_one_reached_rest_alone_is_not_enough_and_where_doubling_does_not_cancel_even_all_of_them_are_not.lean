/-
name: APFVoid_one_reached_rest_alone_is_not_enough_and_where_doubling_does_not_cancel_even_all_of_them_are_not
title: One reached rest alone is not enough, and where doubling does not cancel even all of them are not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. oneInsufficient: for each setting there is a whole-number additive reading that is nought there and not at another.
 2. parityBoundary: the first entry, read modulo two, is nought at every reached rest, and tells the two turns apart on another array.
note: Void: so both conditions of the two-check criterion are needed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_OneEntryOfAnArrayAsAnAdditiveReadingAndTheFirstEntryModuloTwo
import Theorems.Thm_APFVoid_for_an_additive_reading_where_doubling_cancels_two_reached_rests_read_as_nought_exactly_when_the_two_members_turns_read_alike_everywhere
import Definitions.Def_APFVoid_ARestOfTheMixedSumAsAnArrayAndTheRestAtEachSignSetting

set_option autoImplicit false

namespace Astra.Cancel316

open APFSib.JointSheets Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

theorem oneInsufficient (u v : Signs) :
    ∃ (R : JointM →+ ℤ) (a b : Signs), R (offerDiff u v)=0 ∧ R (offerDiff a b)≠0 := by
  rcases fourWitnesses u v with h|h|h|h <;> rw [h] <;>
    first
    | exact ⟨entry 0 1,(true,true),(true,true),by decide,by decide⟩
    | exact ⟨entry 0 0,(true,true),(true,false),by decide,by decide⟩

-- Without the doubling condition even the full reached family is insufficient.

theorem parityBoundary :
    (∀ u v, parityEntry (offerDiff u v)=0) ∧
    ∃ A, parityEntry (knockSecond A) ≠ parityEntry (knockFirst A) := by
  constructor
  · intro u v
    rcases fourWitnesses u v with h|h|h|h <;> rw [h] <;> decide
  · exact ⟨!![0,0;1,0],by decide⟩

end Astra.Cancel316
