/-
name: APFVoid_TheHomeReferenceKeptInEitherOfTwoSenses
title: The home reference kept, in either of two senses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. retained: the measured home joint is as it was, or the reference followed apart is.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheParityOfTheFourEntriesOfAJointAndTheCasesAFieldCanBeInBeforeTheWriter
import Definitions.Def_APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl
import Theorems.Thm_APFVoid_on_the_three_original_keys_a_preparation_that_gives_the_home_reference_back_gives_the_whole_starting_field_back
import Theorems.Thm_APFVoid_with_the_second_packet_left_out_the_writers_guard_fails_and_with_the_reference_changed_both_signs_are_written_at_three_epsilon

set_option autoImplicit false

namespace Astra.FixedTrials093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (zeroJ)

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

/-- Either the measured home joint is fixed, or the reference summand by itself
    is fixed at home after evaluation through these same operations. -/
def retained (m : Memory) (w : LocalWord) (y : Room) : Prop :=
    y.1.2 site site = home ∨
    (FieldContinuation.terminal w (FirstPairRecord.start site false m)).1.2 site site = home

end Astra.FixedTrials093
