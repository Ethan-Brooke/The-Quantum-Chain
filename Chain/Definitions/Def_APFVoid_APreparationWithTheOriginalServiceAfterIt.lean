/-
name: APFVoid_APreparationWithTheOriginalServiceAfterIt
title: A preparation with the original service after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. whole: the word with the original service at its end.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCasesAFieldCanBeInWithOneMoreKey
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself
import Theorems.Thm_APFVoid_with_one_more_key_a_word_that_gives_the_home_reference_back_still_gives_the_whole_starting_field_back
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached

set_option autoImplicit false

namespace Astra.FourTrials093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writer)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Lineage091 (atSix91)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.FixedReference093

open Astra.FixedTrials093 (retained)

def whole (w : LocalWord) : LocalWord := w.append sameWord.val.2

end Astra.FourTrials093
