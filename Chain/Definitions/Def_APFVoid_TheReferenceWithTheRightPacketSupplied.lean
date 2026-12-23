/-
name: APFVoid_TheReferenceWithTheRightPacketSupplied
title: The reference with the right packet supplied
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. supplied: the bare reference with the exact right packet added.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeOffersAtAReachedPairAndTheSixAndEightStateMachines
import Theorems.Thm_APFVoid_on_the_bare_reference_a_native_word_that_gives_the_home_joint_back_leaves_every_field_as_it_was_and_the_old_service_still_runs

set_option autoImplicit false

namespace Astra.EmptyOffer093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Probes310 (paid)

open OccupiedFlight (charge charge_append)

open NativeReference093 (clear clearFrag)

open SecondPort093 (reference RPort)

open SecondControl093 (launch openWord expose)

open PortFlight093 (writerAt packet)

/-- A positive control for cancellation: change only the launch field by supplying the
    exact packet. Both calibration words really run with the same memory and signs. -/
def supplied := WriterBoundary.addField reference (packet true 4)

end Astra.EmptyOffer093
