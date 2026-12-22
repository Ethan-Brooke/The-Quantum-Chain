/-
name: APFAuditor_TheSignedCountsOfFourRingsAddedAndAReadingWithOneMarkedOutput
title: The signed counts of four rings added, and a reading with one marked output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. corner, total: a ring's two outputs one less the other, and the four rings added. bits: a reading of two rings by its four outputs.
 2. point: the reading marked at one output alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat
import Theorems.Thm_APFAuditor_the_old_family_and_both_orders_of_two_members_runs_on_it_are_whole_paid_experiments_and_each_member_acts_by_one_run_at_every_index_of_the_other

set_option autoImplicit false

namespace APFAuditor.Parity290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

def corner (F : Rd (2 * 2) → ℤ) (i j : Fin 2) : ℤ :=
  F (ringAt (i,j),false) - F (ringAt (i,j),true)

def total (F : Rd (2 * 2) → ℤ) : ℤ :=
  corner F 0 0 + corner F 0 1 + corner F 1 0 + corner F 1 1

def bits (a b c d : Bool) : Outs 2 :=
  fun p => if p.1 = 0 then (if p.2 then b else a) else (if p.2 then d else c)

def point : Outs (2 * 2) := fun p => decide (p = (ringAt ((0 : Fin 2),(0 : Fin 2)), false))

end APFAuditor.Parity290
