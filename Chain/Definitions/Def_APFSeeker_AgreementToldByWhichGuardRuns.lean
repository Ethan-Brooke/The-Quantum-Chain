/-
name: APFSeeker_AgreementToldByWhichGuardRuns
title: Agreement told by which guard runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: active. Before any port is paid for.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Real.Basic
import Theorems.Thm_APFSeeker_The_nine_deliveries_of_035_keep_the_registered_trial_and_its_whole_task_and_if_a_seat_may_be_empty_no_function_of_the_room_and_its_records_gives_the_product_of_the_two

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open UnitSeats096 (entry entryIff entryFee)

open scoped Classical

/-- An answer obtained by the admission of one of the original five offered
guards. The raw state following cleanup does not contain this label. -/
def active (C : NNReal) (a b : Seat) : Prop :=
  ∃ k, k ≠ (2 : Fin 5) ∧ InClass C gTwo source ⟨_,entry a b k⟩

variable (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)

include hc hr

end Seeker.Link371
