/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
title: The held modulator sent through the second port of writer 093: its flight, its gate, its words and its measured readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: definitions only.
statement: Supplied definitions: the packet, the occupied starting field and the flight; the readings at the second port and at
 the writer; the preparation of the two rings and the four fixed questions; the words that inspect, fly and turn; the
 rooms they reach; the measured readings; and the setting of the first ring.
note: Definitions for the five Void rows of this pass.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_passes_the_relay_to_both_rings_at_the_same_three_keys
import Definitions.Def_APFSeeker_SharedWordsFromModes93
import Theorems.Thm_APFSeeker_the_fixed_window_runs_on_the_original_two_mark_addresses_before_a_single_writer
import Theorems.Thm_APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys

set_option autoImplicit false

namespace Astra.PortFlight093

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField onlyAtJ gainPair zeroJ)

open APFOne

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.WriterBoundary (addField)

open Seeker.Ports093 (port93)

/-- The literal historical reference plus packet (4,0), including the zero right summand. -/
def packet (side : Bool) (a : ℤ) : JField :=
  CornerScalar.field (a,0) (onlyAtJ site (port93 side) TwoWays.singlet)

def signal : JField := addField (packet false 4) (packet true 0)

def seed : JField := addField (Seeker.Coupling.source false) signal

def flight (n : ℕ) (F : JField) := fly^[n] F

def rightAt (n : ℕ) (F : JField) := flight n F site (port93 true)

def writerAt (n : ℕ) (F : JField) := gainPair false (flight n F site site)

end Astra.PortFlight093

namespace Astra.PortGate093

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open APFMark.Inside (twoModulators Wire runWire drawCell signZ)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (after nativeWord)

open Seeker.Frame194 (paired reading vector)

open Seeker.Drive197 (gate lit)

open Seeker.Relay196 (bank present members backSigns)

open Seeker.Interface149 (eight)

open APFSib.Undoing (splitA splitB famSum)

open APFPaper6.MarkWorld (relay)

def prepare (k : Fin 2) : LocalWord :=
  ((Seeker.Return.pass Seeker.Return.order).append Seeker.Past245.sharedWord).append (nativeWord k)

def ready (k : Fin 2) (s : Room) :=
  after k (Seeker.Past245.sharedAt (Seeker.Return.settled s))

def flag (e : Expr) (s : Room) := value (drawCell (1,17) s.2 e)

def literal (v : Bool) : Expr := if v then .cross .blank else .blank

def question (k : Fin 4) : Expr :=
  APFOne.RelativeRead.conjE (gate true) (APFOne.RelativeRead.conjE
    (APFOne.RelativeRead.eqE (.var 5) (literal (eight (k+1) 3)))
    (APFOne.RelativeRead.eqE (.var 9) (literal (eight (k+1) 7))))

def wire (k : Fin 4) : Wire twoModulators.dims :=
  (fun _ => question k,fun j => .var (2+j.val))

def inspect (k : Fin 4) : LocalWord :=
  .cons (.marks (0,0) (.wire twoModulators (wire k)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def flagged (k : Fin 4) (s : Room) : Room := (s.1,runWire twoModulators.dims (wire k) s.2)

end Astra.PortGate093

namespace Astra.PortDelivery093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField gainPair zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (knock writer writeServe pairKey)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Relay196 (bank present)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Astra.PortFlight093

/-- The marks can be arbitrary. The grid and blank book are fixed. -/
def start (m : Memory) : Room := ((fun _ => false,seed),m)

def turns : ℕ → LocalWord
  | 0 => .nil _
  | n+1 => (turns n).append Seeker.Past245.coupled

def spun (k : ℕ) (s : Room) := (act knock)^[k] s

def written (s : Room) := act (writer site) (atSix91 s)

def finish (s : Room) := ServingMotion.finish (written s)

def measuredPort : Joint2 := (⟨8,-4,-16,4⟩,⟨16,4,-8,-4⟩)

def measuredWrite : Joint2 := (⟨0,0,0,-8⟩,⟨0,8,0,0⟩)

end Astra.PortDelivery093

namespace Astra.PortDelivery093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField gainPair zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (knock writer writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Relay196 (bank present)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Astra.PortFlight093 Astra.PortGate093

def prefixWord (side : Fin 2) (p : Fin 4) : LocalWord :=
  ((((prepare side).append present).append (inspect p)).append (laps101 4)).append (turns p.val)

def portRoom (side : Fin 2) (p : Fin 4) (s : Room) : Room :=
  spun p.val (room101 4 (flagged p (bank (ready side s))))

noncomputable def whole (side : Fin 2) (p : Fin 4) := (prefixWord side p).append sameWord.val.2

def complexProduct (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)

end Astra.PortDelivery093

namespace Astra.PortSettings093

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Prepare150 (reached knocks nextPhase atPhase)

open Seeker.Trial150 (LocalWord)

open Seeker.Return (pass order settled)

open Astra.PortDelivery093 Astra.PortGate093

def tune (n : Fin 4) : LocalWord := (pass order).append (knocks 0 n.val)

def tuned (n : Fin 4) (s : Room) := reached 0 n.val (settled s)

end Astra.PortSettings093
