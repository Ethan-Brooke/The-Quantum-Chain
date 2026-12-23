/-
name: APFVoid_the_independent_emitter_fed_by_the_calibrated_memory_brings_the_two_rings_to_the_two_ports_by_one_native_word
title: The independent emitter fed by the calibrated memory brings the two rings to the two ports by one native word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For every memory there is one calibration at which, for each dial place, the emitter's field from that memory is flown by one
    three-tick word to the two ports, the first ring to the first and the second to the second.
note: The step from the memory to the emitter field is supplied, as in the earlier work. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_same_word_shows_the_signed_contacts_on_every_starting_field_and_a_reading_that_goes_with_the_quarter_turn_cannot_blank_the_off_settings
import Theorems.Thm_APFVoid_three_ticks_of_the_independent_emitter_bring_the_second_ring_to_the_second_port_on_one_heading_and_take_the_reference_from_home
import Definitions.Def_APFVoid_TheSettingWordWithItsContactsShownOnAnyStartingField

set_option autoImplicit false

namespace Astra.SecondSourceBinding093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open Seeker.Dispatch (Room)

open Seeker.Contact (Memory)

open Seeker.Frame194 (reading)

open Seeker.Orbit101 (room101 laps101)

open PortFlight093 (seed)

open SecondControl093 (expose launch)

open SecondDisplay093 (display)

open APFOne.Seeker.IndependentInlet (amplitude packet)

open APFMark.Inside (firstOf secondOf)

/-- Use the old emitter's own state-to-field constructor, on the actual calibrated E4
    source. From that supplied cut one and the same original word reaches the two ports. -/
theorem stored (m : Memory) : ∃ n : Fin 4, ∀ k : Fin 4,
    let x := expose (launch m seed) n k
    let s : Room := ((x.1.1,packet x),x.2)
    let v := display k
    Executes step (SecondControl093.openWord n k) (launch m seed) x ∧
    Executes step (laps101 1) s (room101 1 s) ∧
    (room101 1 s).1.2 site (port93 false) =
      (⟨v.r,v.x,0,0⟩,⟨-v.r,-v.x,0,0⟩) ∧
    (room101 1 s).1.2 site (port93 true) =
      (⟨0,0,-v.y,-v.z⟩,⟨0,0,v.y,v.z⟩) := by
  obtain ⟨n,h⟩ := SecondControl093.independent m
  refine ⟨n,?_⟩; intro k x s v
  obtain ⟨go,_,_,rd,_,_⟩ := h k seed
  have field := EmitterFlight093.arrivals (amplitude (firstOf x.2)) (amplitude (secondOf x.2))
  have l : (room101 1 s).1.2 site (port93 false) =
      (⟨(reading x).r,(reading x).x,0,0⟩,⟨-(reading x).r,-(reading x).x,0,0⟩) := field.1
  have r : (room101 1 s).1.2 site (port93 true) =
      (⟨0,0,-(reading x).y,-(reading x).z⟩,⟨0,0,(reading x).y,(reading x).z⟩) := field.2
  change reading x = v at rd
  rw [rd] at l r
  exact ⟨go,Seeker.Orbit101.lapRun101 1 s,l,r⟩

end Astra.SecondSourceBinding093
