/-
name: APFVoid_ASlotOn096WhoseRouteIsPickedByAHeldPhase
title: A slot on 096 whose route is picked by a held phase
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 phase, preparePhase, display: the two phases, how each is set, and the room that shows it. cleanWire, clean: a wire that restores the service's own memory. offer: the test of a phase and then a lap. Routed: a history made of
 such slots.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HistoriesOfTwoRoutesOn096TheirCountsAndTheQuestionsAskedOfThem
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_on_096_what_can_follow_a_history_of_two_routes_is_fixed_by_how_many_of_each_there_were_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
import Theorems.Thm_APFVoid_all_four_phases_are_sent_from_one_starting_room_and_the_displayed_second_member_fixes_the_second_port_and_the_writer

set_option autoImplicit false

noncomputable section

namespace Astra.HeldRoute096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators drawCell runWire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Relay196 (present bank)

open Astra.EmissionMultiplicity (W kept source)

open Astra.PortGate093 (prepare ready inspect flag question flagged)

open Astra.PortSettings093 (tune tuned)

open Astra.TwoRouteCounts096 (block room advance aCount bCount)

def phase (b : Bool) : Fin 4 := if b then 2 else 0

def preparePhase (n : Fin 4) : W := ((tune n).append (prepare 0)).append present

def display (n : Fin 4) (s : Room) := bank (ready 0 (tuned n s))

/-- One fixed wire restores the literal template from the original 096 service,
including both listed cells and all interiors. -/
def cleanWire : Wire twoModulators.dims :=
  (fun i => embed (kept.2.1 i),fun j => embed (kept.2.2 j))

def clean : W := .single (.marks (0,0) (.wire twoModulators cleanWire))

/-- Same two offers on every prepared display. The existing 093 test is the
only state-dependent guard before the respective native 096 flight. -/
def offer (b : Bool) : W := ((inspect (phase b)).append clean).append (block b)

inductive Routed : List Bool → W → Prop where
  | start : Routed [] (TwoRouteCounts096.trial [])
  | slot {l w} (prior : Routed l w) (b : Bool) (n : Fin 4) :
      Routed (b::l) (w.append ((preparePhase n).append (offer b)))

end Astra.HeldRoute096
