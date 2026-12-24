/-
name: APFVoid_TwoFamiliesPutIntoTheLineAndWhatCanFollow
title: Two families put into the line and what can follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: input, admits, read. And the answer read at the end.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARowOfTrialsWithAStopTestAtTheEnd
import Theorems.Thm_APFVoid_A_finite_row_of_such_trials_with_a_stop_at_the_end_runs_exactly_when_it_is_a_full_set_of_legal_meetings_at_three_units_whatever_its_length

set_option autoImplicit false

noncomputable section

namespace Astra.Complete096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open RailReference096 (ending reference signal)

open JointReading096 (finalRoom grid pad Family J)

open JointFlight096 (Slot route code)

open Line096

open MeetAll096 (word spent run)

def input (a b : Family) := load a[0]? a[1]? b[0]? b[1]?

variable (a b : Family) (ha : a.length≤2) (hb : b.length≤2)

include ha hb

def admits (a b : Family) (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :=
  ∃ p, InClass C gTwo source ⟨g,(word (input a b) p).append v⟩

def read (a b : Family) (C : NNReal) : ℤ := RailReading096.read fun way =>
  {n | ∃ s, admits a b C (.single
     (TwoRouteCounts096.probe way (RouteRim096.diagonal (if way then (n:ℤ) else -(n:ℤ))) s))}

end Astra.Complete096
