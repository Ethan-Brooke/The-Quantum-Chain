/-
name: APFVoid_TheBlankField
title: The blank field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. empty: nothing at any pair of places.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ACandidateThatAddsTheCalculatedPacketAtTheRightPort
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself
import Theorems.Thm_APFVoid_with_the_left_packet_taken_away_the_mounted_copy_still_writes_and_an_independent_source_at_the_right_port_would_not
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached

set_option autoImplicit false

namespace Astra.SecondBoundary093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ)

open OccupiedFlight (charge charge_append)

open Seeker.Frame194 (reading)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open PortDelivery093 (start finish)

open SecondControl093 (expose openWord launch)

open SecondPort093 (inject RPort)

open SecondDisplay093 (signed)

open NativeKeeper093 (root offer)

open NativeInletBill093 (dial)

def empty : JField := fun _ _ => zeroJ

end Astra.SecondBoundary093
