/-
name: APFAuditor_TheSecondMembersQuarterTurnAsTwoKnocksAndTheSameKnockedBack
title: The second member's quarter turn as two knocks, and the same knocked back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. turn: knock its ring 0, knock its ring 1. forward, reverseTurn: done at every ring of the first member, as knocks and as knocks back.
 2. readF, readB: what each leaves held, from the seat.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat
import Theorems.Thm_APFAuditor_the_old_family_and_both_orders_of_two_members_runs_on_it_are_whole_paid_experiments_and_each_member_acts_by_one_run_at_every_index_of_the_other

set_option autoImplicit false

namespace APFAuditor.Mirror290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

def turn : List (RMove 2) := [.knock 0, .knock 1]

def forward := holdsOf (secondRun 2 turn)

def reverseTurn := holdsOf (secondRun 2 (knockedBack turn))

def readF := doneTo forward (fun _ => true)

def readB := doneTo reverseTurn (fun _ => true)

end APFAuditor.Mirror290
