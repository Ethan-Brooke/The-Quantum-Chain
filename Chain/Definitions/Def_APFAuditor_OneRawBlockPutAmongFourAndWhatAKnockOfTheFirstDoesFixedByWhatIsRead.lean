/-
name: APFAuditor_OneRawBlockPutAmongFourAndWhatAKnockOfTheFirstDoesFixedByWhatIsRead
title: One raw block put among four, and what a knock of the first does fixed by what is read
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 297, on builder 633, Closet 7ded3dea7, auditor/297/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is
 changed.
status: definitions only.
statement: in words.
 put: one raw block among four. fixedFirst: joints read alike are read alike when the first has taken a knock. Test: the three conditions, the third in either form. witness: a held pair. atRing: one ring of
 what M reads.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions
import Definitions.Def_APFBuilder_WhatAKnockOfTheFirstDoesIsFixedByWhatTheyHoldAndTwoByThemselves
import Theorems.Thm_APFAuditor_with_two_headings_on_each_side_the_three_conditions_can_all_be_met_and_the_turns_of_the_two_differ_and_changing_one_members_headings_over_is_what_fails
import Theorems.Thm_APFBuilder_the_third_of_those_conditions_asks_no_more_than_that_what_a_knock_of_the_first_does_is_fixed_by_what_they_hold_and_two_by_themselves_shut_out_nothing

set_option autoImplicit false

namespace APFAuditor.Four297

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

variable {W : Type*} [AddCommGroup W] {K : W →+ W} {J : Blocks →+ W}

def put : Joint →+ Blocks where
  toFun A := ((A,0),(0,0))
  map_zero' := rfl
  map_add' A B := by simp

def fixedFirst (J : Blocks →+ W) : Prop :=
  ∀ A B, J A = J B → J (left A) = J (left B)

structure Test (K : W →+ W) (J : Blocks →+ W) : Prop where
  more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • K (J A)
  swap : reaches K J across
  third : reaches K J together ∨ fixedFirst J

/-- A pure pair distinguishes the answers even with ring names free. -/
def witness : Blocks := held 0 3 0 1

def atRing (w : Out) (t : Bool × Bool) : Z :=
  if t.1 then (if t.2 then w.2.2 else w.2.1)
  else (if t.2 then w.1.2 else w.1.1)

end APFAuditor.Four297
