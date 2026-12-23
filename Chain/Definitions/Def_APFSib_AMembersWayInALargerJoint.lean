/-
name: APFSib_AMembersWayInALargerJoint
title: A member's way in a larger joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. through: the way of a member of a joint that is itself a member of a larger joint.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Definitions.Def_APFSib_WhatOneSaysOfAnotherAndATurnTakenWithTheJointOrAgainstIt
import Theorems.Thm_APFSib_three_in_a_ring_each_saying_the_next_is_false_cannot_be_called_and_opposite_is_the_liars_sentence_word_for_word

set_option autoImplicit false

namespace APFSib.NoFirst

/-- A member of a joint that is itself a member of a larger joint: its way in the larger one. -/
def through (inner outer : Bool) : Bool := inner == outer

end APFSib.NoFirst
