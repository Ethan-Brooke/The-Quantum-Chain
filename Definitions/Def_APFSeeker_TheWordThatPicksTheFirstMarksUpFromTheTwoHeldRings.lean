/-
name: APFSeeker_TheWordThatPicksTheFirstMarksUpFromTheTwoHeldRings
title: The word that picks the first marks up from the two held rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: second, bits, gate, pickup, inbound. The second marks are set.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ThePhasesOfTheFirstMarksOfTwoMembersAndTheWordThatHoldsTwoRingsThere
import Theorems.Thm_APFSeeker_From_the_original_source_two_rings_can_be_held_each_at_any_of_its_four_phases_at_three_records_with_the_whole_task_kept

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Interface149 (eight)

open Seeker.Trial150 (Complete)

open PortGate093 (literal)

open APFMark.Inside (drawCell)

def second (p : Data) (b t : Bool) :=
  if b then p.2 (1,t) else p.1 (1,t)

def bits (p : Data) (b : Bool) (i : port) :=
  if b then p.2 i else p.1 i

def gate (b t : Bool) : Expr :=
  .var (2 + (if b then 9 else 0) + (if t then 8 else 4))

/-- Only second-coordinate settings are supplied here. First-coordinate signs
    come through the already-held gates at the time of contact. -/
def pickup (other : Bool → Bool → Bool) : Lead :=
  board fun b i => if i.1 = 0 then gate b i.2 else literal (other b i.2)

def inbound (p : Data) := (start p).append (applyWire (pickup (second p)))

end Seeker.Delivery376
