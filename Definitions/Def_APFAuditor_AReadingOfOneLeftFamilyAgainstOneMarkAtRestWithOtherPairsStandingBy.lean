/-
name: APFAuditor_AReadingOfOneLeftFamilyAgainstOneMarkAtRestWithOtherPairsStandingBy
title: A reading of one left family against one mark at rest with other pairs standing by
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: InContext, column. And the column of a family of pairs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity
import Theorems.Thm_APFSib_If_the_adding_sentence_reaches_what_two_hold_together_whatever_is_read_of_it_goes_by_the_pairs_of_their_two_numbers_and_nothing_more_and_a_turn_of_either_is_one_turn

set_option autoImplicit false

namespace APFAuditor.Background303

open APFSib.Nowhere APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether
  APFSib.TheCalculussRing

variable {A B X : Type} [DecidableEq A] [DecidableEq B]

/-- Read one left family against one resting mark in a fixed context. -/
def InContext (R : Family (A × B) → X) : Prop :=
  ∀ (D : Family (A × B)) (l : B), OnlyThrough fun s => R (D + together s {(l,rest)})

omit [DecidableEq A] in
def column (l : B) (P : Family (A × B)) : Family A :=
  (P.map fun z => if z.1.2 = l then ({(z.1.1,z.2)} : Family A) else 0).sum

end APFAuditor.Background303
