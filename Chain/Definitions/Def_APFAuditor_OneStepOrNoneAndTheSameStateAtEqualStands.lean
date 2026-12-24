/-
name: APFAuditor_OneStepOrNoneAndTheSameStateAtEqualStands
title: One step or none and the same state at equal stands
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 301 (Closet auditor/301), 23 December 2026, 14:02, her answer to Sib 671 and 672. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: One, Ends. Conditions on one ring over every run of steps of the two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhoseRingItIs
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow

set_option autoImplicit false

namespace APFAuditor.Roles301

open APFAuditor.Paths300 APFSib.WhoseRing APFSib.TheCalculussRing

open APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

def One (z : Hist → Stand) : Prop :=
  ∀ b h, z (b::h) = z h ∨ z (b::h) = knock (z h)

def Ends (z : Hist → Stand) : Prop :=
  ∀ p q, pos p = pos q → z p = z q

end APFAuditor.Roles301
