/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_TheRelayForNativeRelayOnAFixedFlight
title: Relay in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Relay157.lean and its original source and build records.
statement: Defines relay data for native relay on a fixed flight, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_matched_flights_and_remote_reception
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing
import Theorems.Thm_APFSeeker_the_original_four_lap_field_transfer_has_the_signed_link_gain

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFMark.Inside (twoModulators sideAt drawCell marksAt)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote extra again)

open Seeker.Trial150 (launch Complete LocalWord)

open Seeker.Signal152 (loaded delivered before)

open Seeker.NativeFlight134 (flight endRoom)

open Seeker.Pair083 (named83)

namespace Seeker.Relay157

noncomputable def arrived (n : Fin 4) (t : Bool) := endRoom (delivered n t)

def finish (s : Room) : Room := ServingMotion.finish (act (writer remote) s)

end Seeker.Relay157
