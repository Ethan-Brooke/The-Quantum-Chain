/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_TheSourceForMatchedFlightsAndRemoteReception
title: Source in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Source153.lean and its original source and build records.
statement: The two positive offers inspect gates on the sender's ring, using the same listed scratch cell. The last wire restores the entire input on success.
-/
import Theorems.Thm_APFSeeker_the_far_signal_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

namespace Seeker.Source153

/-- The two positive offers inspect gates on the sender's ring, using the same
listed scratch cell. The last wire restores the entire input on success. -/
def offer (k : Bool) : LocalWord :=
  Tap150.test (Timed150.j 0 (if k then 1 else 0))

end Seeker.Source153
