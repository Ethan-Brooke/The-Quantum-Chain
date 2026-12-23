/-
name: APFVoid_three_ticks_of_the_independent_emitter_bring_the_second_ring_to_the_second_port_on_one_heading_and_take_the_reference_from_home
title: Three ticks of the independent emitter bring the second ring to the second port on one heading, and take the reference from home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From Seeker's four sites three ticks bring the first ring's number to the first port and the second's to the second.
 2. What arrives has one heading filled, so it is not a signed packet of 093 for any value but nought.
 3. The reference and the one-packet field have nothing at home after those ticks.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt
import Definitions.Def_APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.EmitterFlight093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField tickSecond zeroJ)

open Seeker.Ports093 (port93)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Seeker.Contact (Memory)

open OccupiedFlight (charge)

open APFOne.Seeker.IndependentInlet (emit rowPackets fromFirst fromSecond lowB highB)

open PortFlight093 (flight)

open PortDelivery093 (start)

/-- Three native ticks from the old four-site emitter, evaluated at the two exact 093
    ports. Only the first ring enters the left reading and only the second enters the right. -/
theorem arrivals (a b : ℤ × ℤ) :
    flight 1 (emit a b) site (port93 false) =
      (⟨a.1,a.2,0,0⟩,⟨-a.1,-a.2,0,0⟩) ∧
    flight 1 (emit a b) site (port93 true) =
      (⟨0,0,-b.1,-b.2⟩,⟨0,0,b.1,b.2⟩) := by
  constructor <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [flight,LoadedInlet.fly,tickSecond,MarkGrid.tickField,MarkWorld.relay,MarkGrid.behind,
      MarkGrid.ahead,emit,rowPackets,fromFirst,fromSecond,lowB,highB,APFOne.Seeker.TicksBeforePair.site,
      APFOne.Seeker.TicksBeforePair.low,APFOne.Seeker.TicksBeforePair.high,port93,site,V3.mk.injEq]

theorem startsAway (a b : ℤ × ℤ) (r : Bool) : emit a b site (port93 r) = zeroJ := by
  cases r <;> rfl

theorem neitherSignedPacket (a b : ℤ × ℤ) (v : ℤ) (h : v ≠ 0) :
    flight 1 (emit a b) site (port93 true) ≠
      (⟨0,0,v,0⟩,⟨-v,0,0,0⟩) := by
  rw [(arrivals a b).2]
  intro eq
  have e := congrArg (fun j : TwoWays.Joint2 => j.2.r) eq
  change 0 = -v at e
  omega

theorem missingHome : flight 1 (Seeker.Coupling.source false) site site = zeroJ ∧
    flight 1 PortFlight093.seed site site = zeroJ := by decide_cbv

/-- This is a single ordinary free word from the supplied emitter field. Its outgoing
    readings are found on the native room itself. -/
theorem runs (m : Memory) (a b : ℤ × ℤ) :
    let s : Seeker.Dispatch.Room := ((fun _ => false,emit a b),m)
    let y := room101 1 s
    Executes step (laps101 1) s y ∧ charge (laps101 1) = ∅ ∧
    y.1.2 site (port93 false) = (⟨a.1,a.2,0,0⟩,⟨-a.1,-a.2,0,0⟩) ∧
    y.1.2 site (port93 true) = (⟨0,0,-b.1,-b.2⟩,⟨0,0,b.1,b.2⟩) :=
  ⟨lapRun101 1 _,lapCharge101 1,(arrivals a b).1,(arrivals a b).2⟩

end Astra.EmitterFlight093
