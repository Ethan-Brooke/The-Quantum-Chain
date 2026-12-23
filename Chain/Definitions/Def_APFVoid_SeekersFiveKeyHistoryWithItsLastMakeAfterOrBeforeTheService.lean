/-
name: APFVoid_SeekersFiveKeyHistoryWithItsLastMakeAfterOrBeforeTheService
title: Seeker's five-key history with its last make after or before the service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. close, select, oldWord, newWord: the last make and reread, and the two words. mask, kept: the field and what is kept.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_first_way_make_and_reread_isolates_the_home_corner_of_weight_one_hundred_twenty_eight
import Definitions.Def_APFVoid_SeekersTwoPreparationsReplayedFromTheStartOfWriter093
import Theorems.Thm_APFVoid_two_four_key_preparations_on_file_reach_the_writer_with_the_reference_changed_and_the_second_port_empty

set_option autoImplicit false

namespace Astra.FiveReplay093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField tickSecond zeroJ madeFirstF)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 Astra.PortDelivery093

open Astra.FourReplay093 (cut prepWord serviceWord returned measured)

def close := Seeker.Close124.close site true

def select (x : Room) := Seeker.Close124.result site true x

noncomputable def oldWord := (serviceWord false).append close

noncomputable def newWord := ((prepWord false).append close).append sameWord.val.2

def mask := madeFirstF site true

def kept : TwoWays.Joint2 := (⟨0,0,8,-8⟩,⟨0,0,0,0⟩)

end Astra.FiveReplay093
