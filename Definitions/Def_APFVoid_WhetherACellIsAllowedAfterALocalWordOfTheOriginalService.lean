/-
name: APFVoid_WhetherACellIsAllowedAfterALocalWordOfTheOriginalService
title: Whether a cell is allowed after a local word of the original service
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the two-sided comparisons of 20 December, Closet void/two-sided-additivity-310-315, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 admission: one if the cell's offer is paid after the word, and nought if not. bit: what the predictor says of that cell.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_two_predictors_answer_every_paid_continuation_of_the_original_full_service

set_option autoImplicit false

namespace Astra.BoundaryAdditivity310

open APFOne Seeker.Probes310

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Service097 (LocalWord)

open Seeker.Dispatch (Room)

open APFSib.Predictor (run)

open Classical in
noncomputable def admission (s : Room) (w : LocalWord) (j : Cell) : ℕ :=
  if paid 1 s w (offer j) then 1 else 0

def bit (z : Headings) (j : Cell) := (showAt z j).toNat

end Astra.BoundaryAdditivity310
