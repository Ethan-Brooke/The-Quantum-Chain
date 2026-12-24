/-
name: APFAuditor_ThePatternsOfAgreementThatOccurAsAYesOrNoForEachMember
title: The patterns of agreement that occur, as a yes or no for each member
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 codes: the one-to-one match.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.Def_APFAuditor_AFiniteProductOfPlanesWithEachMembersQuarterTurnAndTheSignsBetweenThem
import Theorems.Thm_APFAuditor_on_a_full_product_of_planes_the_quarter_turns_of_any_two_members_agree_or_are_opposite_and_opposite_twice_is_the_same_so_no_three_are_opposite_in_pairs

set_option autoImplicit false

noncomputable section

namespace Auditor.Sectors241

open Complex

variable {k : ℕ}

def codes (k : ℕ) : {e : Signs k // occupied e} ≃ (Fin k → Bool) where
  toFun e i := e.val (some i) none
  invFun t := ⟨pattern t,occurs t⟩
  left_inv e := Subtype.ext (classification e.property).symm
  right_inv t := by funext i; simp [pattern,bit]

end Auditor.Sectors241
