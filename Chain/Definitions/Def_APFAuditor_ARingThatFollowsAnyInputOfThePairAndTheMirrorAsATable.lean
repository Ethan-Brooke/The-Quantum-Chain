/-
name: APFAuditor_ARingThatFollowsAnyInputOfThePairAndTheMirrorAsATable
title: A ring that follows any input of the pair and the mirror as a table
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 300 (Closet auditor/300), 23 December 2026, 13:21, her answer to Sib 670; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: traceBit, mirror. Crossed once when its input is.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_RunsOfStepsOfEitherOfTwoAndRingsThatFollowThem
import Theorems.Thm_APFAuditor_If_only_the_total_of_a_fixed_signed_sum_of_rings_agrees_at_equal_ends_of_two_the_rings_that_a_round_turns_over_cancel_and_those_left_stand_by_how_the_two_stand

set_option autoImplicit false

namespace APFAuditor.Bounds300

open APFAuditor.Paths300 APFSib.PutTogether APFSib.ThisIsAdditivity APFSib.Proposition

open APFSib.TheCalculussRing APFCalculus LawsOfForm

/-- Track the complement of the input by crossing once if needed. -/
def traceBit (f : Pair → Bool) : Hist → Stand
  | [] => (f (rest,rest),false)
  | b::p =>
    let q := traceBit f p
    if bit q = f (pos (b::p)) then q else knock q

def mirror (s t : Family Unit) := number s () * star (number t ())

end APFAuditor.Bounds300
