/-
name: APFAuditor_APairingThatStretchesTheSecondsSidePartByAWholeNumber
title: A pairing that stretches the second's side part by a whole number
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 G: the whole Gaussian numbers. B: the pairing for a given m.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence

set_option autoImplicit false

namespace Auditor.Orientation242

open APFOccupant.Crossings APFSib.TheFoldFromTheRule

abbrev G := GaussianInt

/-- Both input pairs are presented in the same coordinates. -/
def B (m : ℤ) (z w : G) : G := z * (⟨w.re, m*w.im⟩ : G)

end Auditor.Orientation242
