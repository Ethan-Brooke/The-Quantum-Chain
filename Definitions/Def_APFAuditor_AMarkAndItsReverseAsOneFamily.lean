/-
name: APFAuditor_AMarkAndItsReverseAsOneFamily
title: A mark and its reverse as one family
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: balanced. Two marks for each start.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingOfOneLeftFamilyAgainstOneMarkAtRestWithOtherPairsStandingBy
import Theorems.Thm_APFAuditor_What_is_read_of_a_family_of_pairs_goes_only_by_the_numbers_of_the_pairs_exactly_when_one_right_mark_at_rest_at_a_time_it_does_so_with_any_other_pairs_standing_by

set_option autoImplicit false

namespace APFAuditor.Retention303

open APFSib.Nowhere APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether

variable {W Uo V : Type} [DecidableEq W]

/-- The two possible source families have the same size and signed counts.
They differ even as unordered multisets. -/
def balanced (q : Stand) : Family Unit := {((),q)} + {((),reverse q)}

end APFAuditor.Retention303
