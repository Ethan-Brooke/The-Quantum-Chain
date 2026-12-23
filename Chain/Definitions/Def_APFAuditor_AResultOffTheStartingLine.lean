/-
name: APFAuditor_AResultOffTheStartingLine
title: A result off the starting line
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Off: the start and the reached value do not lie on one real line.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_UnitWaysAsNumbersAndAComparisonUpToATurn
import Theorems.Thm_APFAuditor_under_the_opposite_rule_every_sum_of_one_or_two_pairs_hides_the_change_over_behind_a_turn_and_three_do_not

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.Joining Auditor251 Auditor255

open Builder.OneUnitAcross595 APFOccupant.Crossings

/-- The input and the reached value span different real lines.
    No direction or gain of the deflection is specified. -/
def Off (x y : GaussianInt) := star x * y ≠ x * star y

end Auditor256
