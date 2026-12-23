/-
name: APFAuditor_TheHostWithEveryEarlierDepositInOneList
title: The host with every earlier deposit in one list
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (266), Closet branch auditor/266-ad076418, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. deposit, together: the contribution at one encounter, and the host with all so far.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoSidesOfADrawingOnAStrip
import Theorems.Thm_APFSib_one_step_of_the_first_takes_its_own_two_marks_and_what_the_second_has_left_on_its_strip_by_the_same_round_while_the_second_stays

set_option autoImplicit false

namespace Auditor266

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn APFSib.OnTheFirstsStrip

def deposit (c : CtxN 1) (s : FamilyN 1) (n : ℕ) := arm ((at_ n c 0).2 3) s

def together (c : CtxN 1) (s : FamilyN 1) (n : ℕ) : FamilyN 1 :=
  at_ n c :: inside c s n

end Auditor266
