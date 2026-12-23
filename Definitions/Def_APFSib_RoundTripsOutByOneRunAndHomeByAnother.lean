/-
name: APFSib_RoundTripsOutByOneRunAndHomeByAnother
title: Round trips, out by one run and home by another
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the weak links one by one, Closet 827903b6e, 22 December 2026, on the author's word to him of 19:08, "Back to work - let's strengthen the weak links"; research, carried under
 record 196. Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 roundTrips: the bill of going out from a preparation by one run and coming home from an end of another.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily
import Theorems.Thm_APFSib_a_count_of_ways_that_no_process_without_a_record_changes_and_whose_parts_over_the_rings_come_to_the_whole_is_the_size_of_their_number_but_for_a_unit

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

section trips

variable (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- Round trips: from the preparation out by the run `w`, and home from an end of the run `w'`. A test of an end is just that, holds that
bring the end back to the seat. -/
noncomputable def roundTrips (P : List (Outs n)) (w' w : List (RMove n)) : ℝ := runScore eps T (endsAfter [w'] P) [w] P

end trips

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

end APFSib.ClosingOnTheOccupant
