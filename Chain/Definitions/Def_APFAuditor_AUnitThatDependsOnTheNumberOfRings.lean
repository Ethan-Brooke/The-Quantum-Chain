/-
name: APFAuditor_AUnitThatDependsOnTheNumberOfRings
title: A unit that depends on the number of rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 counted, part: the number of rings times the size of a family, and of its part on one ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily
import Theorems.Thm_APFSib_a_count_of_ways_that_no_process_without_a_record_changes_and_whose_parts_over_the_rings_come_to_the_whole_is_the_size_of_their_number_but_for_a_unit

set_option autoImplicit false

namespace APFAuditor.Look296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j n : ℕ}

/-- A width-dependent unit. Parts add at each width and all positions
use the same rule. A single occupied coordinate costs n times its size. -/
noncomputable def counted (d : ℕ) (F : List (Outs d)) : ℝ :=
  d * APFSib.ClosingOnTheOccupant.sizeOf F

noncomputable def part (d : ℕ) (F : List (Outs 1)) : ℝ :=
  d * APFSib.ClosingOnTheOccupant.sizeOf F

end APFAuditor.Look296
