/-
name: APFVoid_OneEntryOfAnArrayAsAnAdditiveReadingAndTheFirstEntryModuloTwo
title: One entry of an array as an additive reading, and the first entry modulo two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 entry: one entry. parityEntry: the first entry modulo two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ARestOfTheMixedSumAsAnArrayAndTheRestAtEachSignSetting
import Theorems.Thm_APFVoid_for_an_additive_reading_where_doubling_cancels_two_reached_rests_read_as_nought_exactly_when_the_two_members_turns_read_alike_everywhere

set_option autoImplicit false

namespace Astra.Cancel316

open APFSib.JointSheets Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

def entry (i j : Fin 2) : JointM →+ ℤ where
  toFun M := M i j
  map_zero' := rfl
  map_add' _ _ := rfl

-- For each single reached setting there is an integer additive reader that
-- cancels there and keeps a nonzero residual at another reached setting.

def parityEntry : JointM →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (entry 0 0)

end Astra.Cancel316
