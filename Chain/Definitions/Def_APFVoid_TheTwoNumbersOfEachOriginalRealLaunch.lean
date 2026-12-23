/-
name: APFVoid_TheTwoNumbersOfEachOriginalRealLaunch
title: The two numbers of each original real launch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 left, right: the numbers of the two members, for each of the two original real launches.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes
import Theorems.Thm_APFVoid_from_either_original_launch_the_pair_of_labels_is_written_copied_and_read_back_at_three_epsilon_with_the_launch_given_by_its_two_open_entries

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (onlyAtJ)

open APFOne.TicksBeforePair (site)

open Seeker.Keep233 Seeker.Source241 Seeker.Fork240

open Seeker.Dispatch (Room)

open Seeker.Pair083 (named83)

open Seeker.Derivation (flatFinish flatWrite)

open Astra.RawCrossed316 Astra.SettingOnly316

def left (side : Bool) : Num4 := ⟨1,0,if side then 1 else -1,0⟩

def right (side : Bool) : Num4 := ⟨if side then -1 else 1,0,1,0⟩

end Astra.Launch316
