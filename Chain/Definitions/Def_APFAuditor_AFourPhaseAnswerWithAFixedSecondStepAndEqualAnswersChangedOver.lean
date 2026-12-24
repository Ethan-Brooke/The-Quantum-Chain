/-
name: APFAuditor_AFourPhaseAnswerWithAFixedSecondStepAndEqualAnswersChangedOver
title: A four-phase answer with a fixed second step, and equal answers changed over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 descends: equal answers stay equal when the inputs are changed over. steps: the second's knock adds a fixed step. bits: the table of the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap
import Theorems.Thm_APFBuilder_read_on_the_unordered_pairs_a_covariant_reading_of_two_counts_is_the_total_with_the_mirror_it_is_the_difference_and_there_is_no_third

set_option autoImplicit false

namespace Auditor.Fold242

open Builder.Fold571

/-- Exchange descends to answer classes. No choice of labels for the exchanged answers. -/
def descends (f : Q → Q → Q) : Prop :=
  ∀ a b x y, f a b = f x y → f b a = f y x

def steps (f : Q → Q → Q) (q : Q) : Prop := ∀ a b, f a (b+1) = f a b + q

def bits (a b : Q) : Q := (if a = 0 ∨ a = 2 then 0 else 1) + 2*b

end Auditor.Fold242
