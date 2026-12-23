/-
name: APFVoid_ARestOfTheMixedSumAsAnArrayAndTheRestAtEachSignSetting
title: A rest of the mixed sum as an array, and the rest at each sign setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 tile: the array with rows (u, v) and (−v, u). offerDiff: the rest of the mixed sum at a sign setting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft
import Theorems.Thm_APFVoid_against_the_same_opposing_reference_the_repeated_sum_leaves_nothing_and_the_mixed_sum_leaves_a_rest_of_squared_size_eight

set_option autoImplicit false

namespace Astra.Cancel316

open APFSib.JointSheets Seeker.Keep233 Seeker.Self232 Seeker.Sheet222 Seeker.Knock132 Seeker.Meet317

def tile (u v : ℤ) : JointM := !![u,v;-v,u]

def offerDiff (u v : Signs) := residual true (pairM (valNum u) (valNum v))

end Astra.Cancel316
