/-
APF Foundation Ledger — definition candidate, 2026-12-10
name: APFSeeker_TheReachedCutsAndServingWordOfTrial091
title: The reached six-tick cut and the original service after a compensated quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 095, 099, 101 and 105, the typed end for record 161, and rows 641 and 642.
status: Names for the original trial in the supplied grid and mark context.
statement: The reached named six-tick cut and the compensated history use the shared writer and return-prefix names from item 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockTrialAndItsOriginalServingCuts
import Definitions.Def_APFSeeker_TheKnownMemoryTurnOfTrial091
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92

set_option autoImplicit false

open APFOne APFPaper6 APFPaper6.TwoWaysGrid APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Lineage091 (atSix91 nextSix91)
open Seeker.Lineage092 (filterInput92)
open Seeker.Dispatch (Room)

namespace Seeker.Marks101

/-- The reached cut on trial 091 following that prefix from its named preparation. -/
noncomputable def source101 := atSix91 (flatFinish named83)

end Seeker.Marks101

namespace Seeker.Compensated105

/-- The complete history on the prescribed memory from the named preparation. -/
noncomputable def fullWord :=
  Seeker.Return099.prefix99.append ((turnFixed Seeker.Marks101.source101.2).append sameWord.val.2)

end Seeker.Compensated105
