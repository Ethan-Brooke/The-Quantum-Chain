/-
name: APFVoid_TheTwoReadingsAfterTheTwelveTickFlightAndWhatTheWriterThenWrites
title: The two readings after the twelve-tick flight, and what the writer then writes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. second, first, sample, sampledFlight, whole, readout: the two makes, and the words and rooms.
 2. taken, wrote: the joint read, and what is written.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwelveTickFlightOfTheOnePacketStartAndTheTwoSelectedColumns
import Theorems.Thm_APFVoid_twelve_plain_ticks_carry_each_selected_heading_to_the_second_port_with_coefficient_minus_six_and_bring_the_reference_there_too

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.RecombinedRead093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (zeroJ onlyAtJ madeFirstF madeSecondF)

open TwoWays (Joint2)

open Seeker.Derivation (sameWord)

open Seeker.Trial150 (LocalWord)

open Seeker.Contact (Memory)

open Seeker.Orbit101 (laps101 lapRun101 lapCharge101)

open OccupiedFlight (charge charge_append)

open PortFlight093 (writerAt)

open PortDelivery093 (start finish service measuredPort)

open RecombinedFlight093 (cut Q tagged)

def second (b : Bool) : Fr gTwo gTwo := .grid _ (.mk gTwo.1 false Q b)

def first (b : Bool) : Fr gTwo gTwo := .grid _ (.mk gTwo.1 true site (!b))

def sample (b : Bool) : LocalWord := .cons (second b) (.single (first b))

def sampledFlight (b : Bool) := (laps101 4).append (sample b)

noncomputable def whole (b : Bool) := (sampledFlight b).append sameWord.val.2

def readout (b : Bool) (m : Memory) := act (first b) (act (second b) (cut m))

def taken (b : Bool) := TwoWays.gainFirst (!b) (TwoWays.gainSecond b measuredPort)

def wrote (b : Bool) : Joint2 :=
  if b then (⟨0,0,0,0⟩,⟨-4,16,0,0⟩) else (⟨0,0,-4,-16⟩,⟨0,0,0,0⟩)

end Astra.RecombinedRead093
