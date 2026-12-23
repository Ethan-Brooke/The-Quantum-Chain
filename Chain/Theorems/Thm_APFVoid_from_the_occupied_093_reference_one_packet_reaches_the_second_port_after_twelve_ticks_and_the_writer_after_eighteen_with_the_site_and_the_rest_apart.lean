/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_from_the_occupied_093_reference_one_packet_reaches_the_second_port_after_twelve_ticks_and_the_writer_after_eighteen_with_the_site_and_the_rest_apart
title: From the occupied 093 reference one packet reaches the second port after twelve ticks and the writer after eighteen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: PROVED (propext only).
statement: in words, by direct calculation on the named field: the occupied reference with amplitude 4 at port one and
 nought at port two.
 1. At the start the second port holds nought, and the first holds the packet.
 2. The immediate write is blocked.
 3. After four three-tick flights the second port holds (8-4i, -16+4i, 16+4i, -8-4i); the packet's own part is given.
 4. After six flights the writer holds (-8i, 8i).
 5. The second site alone, and the field with that site removed, give (4-20i, 4+20i) and (-4+12i, -4-12i).
note: Removing the second site changes the pair kept and leaves the writer live. No packet is hidden at the start.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false
set_option cbv.warning false

namespace Astra.PortFlight093

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField onlyAtJ gainPair zeroJ)

open APFOne

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.WriterBoundary (addField)

open Seeker.Ports093 (port93)

theorem initial : rightAt 0 seed = zeroJ ∧
    seed site (port93 false) = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) := by decide +kernel

theorem immediate : writerAt 2 seed = zeroJ := by decide_cbv

theorem delayedPort : rightAt 4 seed = (⟨8,-4,-16,4⟩,⟨16,4,-8,-4⟩) := by decide_cbv

theorem signalPort : rightAt 4 signal = (⟨0,0,-24,0⟩,⟨24,0,0,0⟩) := by decide_cbv

theorem delayedWriter : writerAt 6 seed = (⟨0,0,0,-8⟩,⟨0,8,0,0⟩) := by decide_cbv

/-- Contribution of the entire second site, including its two other components. -/
theorem throughRight :
    writerAt 2 (onlyAtJ site (port93 true) (rightAt 4 seed)) =
      (⟨0,0,4,-20⟩,⟨4,20,0,0⟩) := by rw [delayedPort]; decide_cbv

theorem withoutRight :
    writerAt 2 (fun p q => if p = site ∧ q = port93 true then zeroJ else flight 4 seed p q) =
      (⟨0,0,-4,12⟩,⟨-4,-12,0,0⟩) := by decide_cbv

end Astra.PortFlight093
