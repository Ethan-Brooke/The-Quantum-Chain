/-
name: APFVoid_OneLoadingPassAndThenTheTrials
title: One loading pass and then the trials
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: launch, live, full, offer, reading. And what can be offered after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoFamiliesPutIntoTheLineAndWhatCanFollow
import Definitions.Def_APFVoid_BringingUpOnePlaceAndSavingThoseBeforeIt
import Theorems.Thm_APFVoid_Whatever_order_the_meetings_take_the_finished_room_is_the_same_and_so_is_every_paid_continuation_as_for_the_run_of_Void_039_with_its_list_of_pairs
import Theorems.Thm_APFVoid_Each_member_can_be_brought_up_once_by_its_own_knocks_while_the_other_bank_keeps_the_places_before_it_and_after_the_fourth_the_whole_line_stands_in_the_room

set_option autoImplicit false

noncomputable section

namespace Astra.Once096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointFlight096 (Slot route)

open JointReading096 (Family grid finalRoom J)

open Line096 MeetAll096

open Complete096 (input)

open LineWire096 (tab)

def launch (a b : Family) : W :=
  (route []).append (Feed096.feed a[0]? a[1]? b[0]? b[1]?)

def live (a b : Family) := Feed096.ready (finalRoom []) a[0]? a[1]? b[0]? b[1]?

def full (a b : Family) (p : List Try) := (launch a b).append (actions p)

def offer (a b : Family) (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :=
  ∃ p, InClass C gTwo source ⟨g,(full a b p).append v⟩

def reading (a b : Family) (C : NNReal) : ℤ := RailReading096.read fun way =>
  {n | ∃ s, offer a b C (.single
    (TwoRouteCounts096.probe way (RouteRim096.diagonal (if way then (n:ℤ) else -(n:ℤ))) s))}

end Astra.Once096
