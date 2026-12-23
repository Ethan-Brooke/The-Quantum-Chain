/-
name: APFVoid_TheScoreOfTheTwoLabelsActuallyWritten
title: The score of the two labels actually written
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 recordedScore: one where the two labels written are opposite, and minus one where they are alike.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_each_of_the_sixteen_sign_patterns_is_reached_and_gives_its_one_pair_in_both_settings_and_a_third_test_tells_the_two_kinds_of_pair_apart

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Price086 (bill86)

open Astra.RawCrossed316

/-- Score the actual two physical pointer values on their label-1 rails. -/
def recordedScore (z : Room) (r : Bool) : Int :=
  if value ((finish z r).2.2 (pin false true)) = value ((finish z r).2.2 (pin true true))
    then -1 else 1

end Astra.SettingOnly316
