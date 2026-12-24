/-
name: APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun
title: The four settings of the comparing load and the noughts a history has with every later run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: bank, skew, quiet, other, complement, zeroProfile. One yes or no for each later run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSignOfARunOfMeetingsOnALoadWhetherItIsNoughtAndTheLaterWord
import Theorems.Thm_APFVoid_A_run_with_further_meetings_is_the_first_run_followed_by_one_and_the_same_later_word_for_every_history_which_runs_at_three_records_and_its_sign_is_the_sum_of_the_two

set_option autoImplicit false

noncomputable section

namespace Astra.VoidCounts096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

def bank (j : Bool) : Family := if j then [1,0] else [0,1]

def skew (i : Site) (t : Trace) := read t (bank i.1) (bank i.2)

def quiet (i : Site) (t : Trace) := cancels t (bank i.1) (bank i.2)

def other (i : Site) : Site := (!i.1,i.2)

/-- An extension by contacts already present on that same load.
    This supplies a comparing test for a fixed pair of candidate histories. -/
def complement (i : Site) (t : Trace) : Trace :=
  let z := skew i t
  if z≤0 then List.replicate (-z).toNat i else List.replicate z.toNat (other i)

/-- A profile retains just one bit per continuation. No reference value,
    length, or signed reading is passed to the comparison. -/
def zeroProfile (t : Trace) : Site → Trace → Prop := fun i p => quiet i (p++t)

end Astra.VoidCounts096
