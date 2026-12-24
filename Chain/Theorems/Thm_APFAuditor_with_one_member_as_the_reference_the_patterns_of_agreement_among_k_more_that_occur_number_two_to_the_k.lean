/-
name: APFAuditor_with_one_member_as_the_reference_the_patterns_of_agreement_among_k_more_that_occur_number_two_to_the_k
title: With one member as the reference, the patterns of agreement among k more that occur number two to the k
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 count: the patterns of signs that occur stand one to one with a yes or no for each of the other members.
note: A count, on the full product. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ThePatternsOfAgreementThatOccurAsAYesOrNoForEachMember
import Theorems.Thm_APFAuditor_on_a_full_product_of_planes_the_quarter_turns_of_any_two_members_agree_or_are_opposite_and_opposite_twice_is_the_same_so_no_three_are_opposite_in_pairs
import Definitions.Def_APFAuditor_AFiniteProductOfPlanesWithEachMembersQuarterTurnAndTheSignsBetweenThem

set_option autoImplicit false

noncomputable section

namespace Auditor.Sectors241

open Complex

variable {k : ℕ}

theorem count (k : ℕ) : Nat.card {e : Signs k // occupied e} = 2 ^ k := by
  rw [Nat.card_congr (codes k),Nat.card_eq_fintype_card,Fintype.card_pi_const]
  simp

end Auditor.Sectors241
