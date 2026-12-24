/-
name: APFAuditor_AdditionOnTheRightWithOneMarkOnTheLeftAndTwoCancellations
title: Addition on the right with one mark on the left and two cancellations
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 302 (Closet auditor/302), 23 December 2026, 14:23, her answer to Sib 673 and builder 647 and 648. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Singles, TwoZeros. The smaller test of the two family laws.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Definitions.Def_APFAuditor_TheFourSettingsOfTwoAndTheTwoSignedComparisons
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Theorems.Thm_APFAuditor_With_both_family_laws_a_reading_by_owned_rings_exists_exactly_when_two_signed_comparisons_hold_and_owners_alone_let_the_mirror_in_if_private_rings_are_read_together

set_option autoImplicit false

namespace APFAuditor.Cuts302

open APFSib.HoldTogether APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether

open APFAuditor.Tests301

variable {V W G : Type} [AddCommGroup G]

variable (J : Family V → Family W → G)

/-- The second union law only with one mark on the left. -/
def Singles : Prop := ∀ k x, Sums (J {(k,x)})

/-- Two left pair cancellations, at rest and after one forward turn.
The right input is a fixed single mark at rest. -/
def TwoZeros : Prop :=
  ∀ k l, let Z := fun q => J ({(k,q)} + {(k,reverse q)}) {(l,rest)}
         Z rest = 0 ∧ Z (knock rest) = 0

end APFAuditor.Cuts302
