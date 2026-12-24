/-
name: APFVoid_TheOutputsThatAQuestionThatMayBeAskedComparesTheHistoryThatDeliversThemAndItsLength
title: The outputs that a question that may be asked compares, the history that delivers them, and its length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: outputs, run, count, witness. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARingOfACompletedReadingAsOneContactOf096AndAListOfReadingsAsAHistory
import Theorems.Thm_APFVoid_A_completed_reading_sent_ring_by_ring_to_contacts_of_096_two_marked_outputs_forward_two_unmarked_back_and_a_split_vacant_reads_as_its_marked_outputs_less_its_rings

set_option autoImplicit false

noncomputable section

namespace Astra.Ask050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

def outputs (T : Outs n → List (Hold n)) (P : List (Outs n)) (x : MayBeAsked n) : List (Outs n) :=
  let E := endsAfter x.1.1 P
  endsOf T E (reference n x.1.2.1 ++ x.1.2.2) E

def run (T : Outs n → List (Hold n)) (P : List (Outs n)) (x : MayBeAsked n) : Tape :=
  line (outputs T P x)

def count (m : ℕ) (x : MayBeAsked n) : ℕ :=
  let k := x.1.1.length*m
  k*((x.1.2.1+x.1.2.2.length)*k)*n

def witness (n : ℕ) : MayBeAsked n := ⟨([[]],1,[]), by simp⟩

end Astra.Ask050
