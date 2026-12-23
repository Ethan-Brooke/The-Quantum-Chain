/-
name: APFVoid_TheGeneratedMapSelectedByTheDisplay
title: The generated map selected by the display
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. readPanel: the room after the map that the display selects.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheInletAsASumOfWordMapsForEachSetting
import Theorems.Thm_APFVoid_the_ring_of_maps_made_from_the_grids_own_words_contains_the_mounted_inlet_on_every_field_and_no_single_word_does_it

set_option autoImplicit false

namespace Astra.WordService093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open TurnWriter (writer)

open TwoWaysGrid (zeroJ)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish service)

open PortSettings093 (tune tuned)

open InletControl093 (stage panel command setting)

open Seeker.Dispatch (Room)

open Seeker.Lineage091 (atSix91)

open Seeker.Derivation (sameWord)

/-- The algebraic output is the writer's starting room. The guard and its
    continuation below use the old step relation on that room. -/
def readPanel (y : Room) : Room :=
  ((y.1.1,WordInlet093.fieldMap (command y) y.1.2),y.2)

end Astra.WordService093
