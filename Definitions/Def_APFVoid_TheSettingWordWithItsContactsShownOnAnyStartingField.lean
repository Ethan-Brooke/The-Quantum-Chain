/-
name: APFVoid_TheSettingWordWithItsContactsShownOnAnyStartingField
title: The setting word with its contacts shown, on any starting field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. expose, openWord: the room and the word. launch: a blank book with any field and memory.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_WordsOfMarkActsAloneAndARoomWithItsGridReplaced
import Theorems.Thm_APFVoid_a_word_of_mark_acts_alone_runs_in_the_same_way_whatever_the_grid_holds_and_the_setting_words_are_such

set_option autoImplicit false

namespace Astra.SecondControl093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank send flip moved backSigns)

open Seeker.Frame194 (reading)

open OccupiedFlight (charge charge_append)

open Seeker.Return (order settled)

open PortSettings093 (tune tuned)

open PortGate093 (prepare ready)

open PortDelivery093 (start)

open InletControl093 (panel stage setting)

open KeptSign093 (controlRoom settingWord)

open SecondDisplay093 (crossed signed quadrature)

open InletRelay093 (amplitude)

def expose (s : Room) (n k : Fin 4) : Room :=
  moved flip (DisplayReplay093.grid s.1 (controlRoom s.2 n k))

def openWord (n k : Fin 4) : LocalWord := (settingWord n k).append (send flip)

def launch (m : Memory) (F : TwoWaysGrid.JField) : Room := ((fun _ => false,F),m)

end Astra.SecondControl093
