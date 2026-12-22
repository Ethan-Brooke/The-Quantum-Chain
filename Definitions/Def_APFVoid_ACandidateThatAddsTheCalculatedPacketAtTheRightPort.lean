/-
name: APFVoid_ACandidateThatAddsTheCalculatedPacketAtTheRightPort
title: A candidate that adds the calculated packet at the right port
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. reference, RPort, inject: the bare reference, the right port, and the candidate map.
 2. accepted: a room with its field replaced.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSettingWordWithItsContactsShownOnAnyStartingField
import Theorems.Thm_APFVoid_the_same_word_shows_the_signed_contacts_on_every_starting_field_and_a_reading_that_goes_with_the_quarter_turn_cannot_blank_the_off_settings

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.SecondPort093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ)

open WriterBoundary (addField)

open PortFlight093 (packet seed writerAt)

open Seeker.Ports093 (port93)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Frame194 (reading)

open Seeker.Derivation (sameWord)

open PortDelivery093 (start finish)

open InletRelay093 (Setting amplitude goalField route)

open InletControl093 (setting)

open SecondDisplay093 (signed)

open SecondControl093 (launch openWord expose)

open OccupiedFlight (charge charge_append)

def reference := Seeker.Coupling.source false

def RPort (F : JField) := F site (port93 true)

/-- Candidate spatial action. No dial, sign selector, left-port read or native execution
    hypothesis is built into this map. The positional coupling is precisely what is tested. -/
def inject (v : Num4) (F : JField) : JField := addField F (packet true (signed v))

def accepted (F : JField) (s : Room) : Room := ((s.1.1,F),s.2)

end Astra.SecondPort093
