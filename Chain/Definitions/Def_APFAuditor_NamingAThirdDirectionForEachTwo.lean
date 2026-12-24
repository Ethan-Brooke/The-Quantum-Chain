/-
name: APFAuditor_NamingAThirdDirectionForEachTwo
title: Naming a third direction for each two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 247, 21 December 2026, Closet auditor/247, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 third: a rule that names for two directions one that is neither.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFTwoG_MarksOnTheGridOnTheTwoGaussianNumber
import Definitions.Def_APFBuilder_ContextsSortedByTheirKeptMarksAndARecordThatCanStillBeMade
import Theorems.Thm_APFBuilder_contexts_sorted_by_their_kept_marks_give_the_fields_end_and_where_a_record_can_still_be_made_objects_no_record_tells_apart_are_one

set_option autoImplicit false

namespace Auditor247

open APFOccupant.AnyRings APFSib.NoRepeats APFPaper5.K1.SideAndRing

open Builder.CallsAsReadings584

variable {n : ℕ} {Pt : Type*} [DecidableEq Pt]

open APFPaper6.TurnRule3 APFTwoG.MarkGrid

/-- A label check only. A third coordinate exists. Its selection as the axis
    of a corner operation is a further assertion. -/
def third (pick : Fin 3 → Fin 3 → Fin 3) : Prop :=
  ∀ i j, i ≠ j → pick i j ≠ i ∧ pick i j ≠ j

end Auditor247
