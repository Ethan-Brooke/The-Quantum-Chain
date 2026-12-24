/-
name: APFSeeker_ARowOfOffersOnOneOriginalService
title: A row of offers on one original service
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Check, session, valid, trial. Each brings its two signs up again.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Real.Basic
import Definitions.Def_APFSeeker_TheFirstSignLoadedAloneAndThePartnerBroughtUpAfter
import Theorems.Thm_APFSeeker_On_the_original_service_the_first_sign_is_loaded_alone_its_partner_is_brought_up_after_it_and_of_the_two_offered_answers_just_the_right_one_runs

set_option autoImplicit false

noncomputable section

namespace Seeker.Guard374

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

abbrev Check := Bool × Bool × Bool

def session : List Check → W
  | [] => .nil _
  | (x,y,b)::l => ((launch x).append (finish y b)).append (session l)

def valid (l : List Check) := ∀ t ∈ l, t.2.2 = decide (t.1 = t.2.1)

def trial (l : List Check) : W := Seeker.Coupling.trial.append (session l)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr

end Seeker.Guard374
