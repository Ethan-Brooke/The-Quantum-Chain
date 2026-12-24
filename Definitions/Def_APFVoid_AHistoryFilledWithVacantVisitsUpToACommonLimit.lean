/-
name: APFVoid_AHistoryFilledWithVacantVisitsUpToACommonLimit
title: A history filled with vacant visits up to a common limit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: filled. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well

set_option autoImplicit false

noncomputable section

namespace Astra.Fill050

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

open Ask050 (count witness)

open Later048 (later time)

variable (eps : ℝ) (T : Outs n → List (Hold n))

/-- The upper limit is shared for a whole experiment. Only the shortfall is filled. -/
def filled (b : ℕ) (P : List (Outs n)) (x : MayBeAsked n) : Tape :=
  later (Ask050.count b x - (Ask050.run T P x).length) (Ask050.run T P x)

end Astra.Fill050
