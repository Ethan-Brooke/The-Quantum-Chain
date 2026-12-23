/-
name: APFVoid_SevenAnswersThatForetellWhatIsAllowedAfterTheOriginalService
title: Seven answers that foretell what is allowed after the original service
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 trial, offer, row, pool: the four trials that leave one part out. ready: what they need of the room. readKeys, keysFromAnswers: the records read from the answers. forecast: whether a word is allowed, from the answers.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_two_predictors_answer_every_paid_continuation_of_the_original_full_service
import Definitions.Def_APFVoid_FourPartsAtOneFixedBoundAndTheTrialsThatLeaveOneOut
import Theorems.Thm_APFVoid_at_one_fixed_bound_four_parts_that_fit_by_threes_and_not_together_are_four_single_records_and_what_an_earlier_word_kept_is_read_by_leaving_each_out

set_option autoImplicit false

namespace Astra.PredictorBoundary310

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories (pairAddress spareAddress probe probe_charge)

open Astra.Fixed097 (Label native address exceptFor)

open Seeker.Dispatch (Room keys)

open Seeker.Service097 (LocalWord)

open Seeker.Probes310 (Headings cut paid)

abbrev trial (i : Label) := Fixed097.word native (exceptFor i)

abbrev offer (i : Label) : WordFrom Fr gTwo := ⟨gTwo, trial i⟩

/-- The original making tests openness. At the predictor cut, rotation of the
    field moves the nonzero component to the fourth coordinate. -/
def ready (s : Room) : Prop :=
  s.1.1 pairAddress = true ∧ TwoWays.firstOpen true (s.1.2 site site)

def row (i : Label) := (exceptFor i).toFinset.image address

def pool := (Finset.univ : Finset Label).image address

open Classical in
/-- Decode rejected offers as a set of original record identities. -/
noncomputable def readKeys (s : Room) (w : LocalWord) : Finset (Rec gTwo) :=
  (Finset.univ.filter (fun i : Label => ¬ paid 1 s w (offer i))).image address

open Seeker.Probes310 (word viewAt extend spin valid beginAt advance predictsEveryPaidWord)

open Seeker.RingTest (D)

open APFSib.Predictor (run)

open APFOne.FirstPairRecord (start)

/-- A four-Boolean ledger decoder that takes just the supplied trial answers. -/
def keysFromAnswers (omissions : Label → Bool) : Finset (Rec gTwo) :=
  (Finset.univ.filter (fun i => omissions i = false)).image address

/-- The comparison consumes seven answers and a typed word. The established
    receiver semantics, the fixed probes and the three-unit tariff are retained. -/
def forecast (omissions : Label → Bool) (cells : Seeker.Probes310.Code)
    (q : WordFrom Fr gTwo) : Prop :=
  (∃ t, Executes step q.2 (cut (Seeker.Probes310.decode cells)) t) ∧
    calibration gTwo (keysFromAnswers omissions ∪ resource gTwo q) ≤ cap 1 gTwo

end Astra.PredictorBoundary310
