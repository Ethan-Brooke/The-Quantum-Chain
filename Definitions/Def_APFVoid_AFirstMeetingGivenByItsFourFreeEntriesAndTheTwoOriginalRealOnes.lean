/-
name: APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes
title: A first meeting given by its four free entries, and the two original real ones
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. inlet: the pair of crossed entries set to one and nought and to minus one and nought, with the other four free.
 2. realInput: the two original real launches among them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_writer_is_open_on_the_nonzero_opposed_sector_and_its_output_has_the_calculated_common_scale
import Definitions.Def_APFVoid_TheScoreOfTheTwoLabelsActuallyWritten
import Theorems.Thm_APFVoid_two_worked_preparations_from_the_named_launch_and_the_labels_written_in_the_two_settings_score_two_together

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (flatFinish flatWrite sameWord)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open Seeker.Self232 Seeker.Sheet222

open Seeker.Source241 (initial written)

open Seeker.Domain089 (afterService89 serveThenSettle89 context89)

open APFOne.OccupiedFlight (charge charge_append)

open Astra.RawCrossed316 Astra.SettingOnly316

open APFPaper6.TwoWays (Joint2)

-- The diagonal entries are entirely free. Both original real launches are in this family.

def inlet (a b c d : ℤ) : Joint2 := (⟨a,b,1,0⟩,⟨-1,0,c,d⟩)

def realInput (side : Bool) : Joint2 :=
  let t : ℤ := if side then -1 else 1
  inlet t 0 (-t) 0

end Astra.Launch316
