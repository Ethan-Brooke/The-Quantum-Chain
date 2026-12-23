/-
name: APFVoid_AWireThatTurnsEveryPlaceOfTheLineAtOnce
title: A wire that turns every place of the line at once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: turn, one, rotate, spin, rise, roll, played, atCut, advanced. Each gate looks only at its own four cells.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks
import Theorems.Thm_APFVoid_On_096_neither_of_the_two_banks_can_be_moved_by_both_of_the_later_single_knocks_whatever_word_was_run_before_and_any_run_of_double_knocks_can_be_cleared_with_no_meeting

set_option autoImplicit false

noncomputable section

namespace Astra.CommonLine096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open EmissionMultiplicity (W source)

open JointReading096 (Family finalRoom)

open Line096 LineWire096 Crossings096 Crossings096.Tile

open HeldPortGate (acted applyWire)

open NativeGuard096 (data Data)

open TwoInputs096 (Phase)

open Seeker.Interface149 (eight)

def turn (x : Seat) := x.map (fun q => q+1)

def one : Card → Card | L x => L (turn x) | R x => R (turn x)

def rotate (t : Line) : Line := ⟨one t.a,one t.b,one t.c,one t.d⟩

/-- No decision tree. Each gate looks only inside its own four-cell block.
    No cross-family read, place exchange, or write to either listed form. -/
def spin : Wire twoModulators.dims :=
  (fun i => .var i.val,
   ![.var 2,.var 3,.cross (.var 5),.var 4,
     .var 6,.var 7,.cross (.var 9),.var 8,
     .var 10,.var 11,.cross (.var 13),.var 12,
     .var 14,.var 15,.cross (.var 17),.var 16,
     .var 18,.var 19])

def rise (s : Room) := acted spin s

def roll (d : Data) : Data :=
  ![d 0,d 1,!d 3,d 2,d 4,d 5,!d 7,d 6,
    d 8,d 9,!d 11,d 10,d 12,d 13,!d 15,d 14,d 16,d 17]

def played (a b : Family) : ℕ → W
  | 0 => Once096.launch a b
  | n+1 => (played a b n).append (applyWire spin)

def atCut (a b : Family) (n : ℕ) := rise^[n] (Once096.live a b)

def advanced (a b : Family) (n : ℕ) :=
    load (turn^[n] a[0]?) (turn^[n] a[1]?) (turn^[n] b[0]?) (turn^[n] b[1]?)

end Astra.CommonLine096
