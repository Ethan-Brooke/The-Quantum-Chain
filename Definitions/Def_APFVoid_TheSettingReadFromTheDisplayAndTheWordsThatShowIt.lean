/-
name: APFVoid_TheSettingReadFromTheDisplayAndTheWordsThatShowIt
title: The setting read from the display, and the words that show it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. command, setting: the setting read from two questions, and the one each count should give.
 2. stage, panel, handoff: the word, its room, and the room given on to the writer.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_a_two_port_relay_mounted_at_the_inlet_gives_plus_four_nought_or_minus_four_and_leaves_every_other_cell_as_it_was
import Theorems.Thm_APFVoid_all_four_phases_are_sent_from_one_starting_room_and_the_displayed_second_member_fixes_the_second_port_and_the_writer

set_option autoImplicit false

namespace Astra.InletControl093

open APFPaper1.Continuation APFPaper6 APFOne

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank)

open Seeker.Prepare150 (nextPhase reached atPhase)

open Seeker.Return (settled order)

open Astra.PortDelivery093 Astra.PortSettings093 Astra.PortGate093

open Astra.InletRelay093 (Setting)

def command (x : Room) : Setting :=
  if flag (question 0) x then .like else if flag (question 2) x then .opposed else .bypass

def setting (k : Fin 4) : Setting :=
  if k = 0 then .like else if k = 2 then .opposed else .bypass

def stage (k : Fin 4) : LocalWord := ((tune k).append (prepare 0)).append present

def panel (k : Fin 4) (x : Room) : Room := bank (ready 0 (tuned k x))

def handoff (x : Room) : Room := InletRelay093.drive (command x) x

end Astra.InletControl093
