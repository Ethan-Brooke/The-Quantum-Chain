/-
name: APFSEO_TheScoreOfTwoRawStatesOnATableOfRecords
title: The score of two raw states on a table of records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: score. Read through the numbers of their outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_FourPreparationsAndTheirComparisons
import Theorems.Thm_APFSEO_Sixteen_comparisons_among_four_preparations_settle_whether_a_table_of_records_is_kept_by_the_second_rings_turn_and_by_the_crossing
import Theorems.Thm_APFSEO_For_holds_of_two_rings_one_test_of_four_bits_settles_whether_two_equal_steps_exchange_the_two_channels_and_no_hold_does_the_exchange_with_a_sign_in_two_equal_steps

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach

open MobiusStudy Complex

noncomputable def score (G : Table) (o p : Raw) : ℝ :=
  tableForm G (coords o) (coords p)

end TwoRingStudy
