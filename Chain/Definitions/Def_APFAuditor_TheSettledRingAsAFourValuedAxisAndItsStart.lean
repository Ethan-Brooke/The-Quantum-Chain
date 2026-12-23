/-
name: APFAuditor_TheSettledRingAsAFourValuedAxisAndItsStart
title: The settled ring as a four-valued axis, and its start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. axis: the ring's two marks as 1, i, -1, -i. start: the ring settled at 00, with its drive.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing
import Theorems.Thm_APFAuditor_if_each_place_with_some_fixed_partner_comes_back_at_four_and_not_at_two_the_rule_is_the_product_and_any_grouping_is_one

set_option autoImplicit false

namespace Auditor255

open APFSib.Liar APFSib.Joining APFCalculus LawsOfForm

def axis (p : Raw) : G :=
  match p.2 3, p.2 7 with
  | false, false => 1
  | true, false => i
  | true, true => -1
  | false, true => -i

def start : Raw := (true, ![false,false,true,false,false,true,true,false])

end Auditor255
