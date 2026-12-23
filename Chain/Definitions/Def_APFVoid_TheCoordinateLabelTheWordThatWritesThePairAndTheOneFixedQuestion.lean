/-
name: APFVoid_TheCoordinateLabelTheWordThatWritesThePairAndTheOneFixedQuestion
title: The coordinate label, the word that writes the pair, and the one fixed question
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. bitZ: the label of the coordinate member. outputWord: the word that writes, copies and tests the pair.
 2. checkZ: the one fixed question asked at the end.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes
import Theorems.Thm_APFVoid_from_either_original_launch_the_pair_of_labels_is_written_copied_and_read_back_at_three_epsilon_with_the_launch_given_by_its_two_open_entries

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Source241 (initial written)

open Seeker.Derivation (flatFinish flatWrite sameWord)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open Astra.RawCrossed316 Astra.SettingOnly316

def bitZ (s : Room) (r : Bool) := (answer (bits (prepared s false true)) r).2

def outputWord (v : Local) (r : Bool) := fromCut (startWord v false true) r

def checkZ (r : Bool) := query (pin (!r) true)

end Astra.Launch316
