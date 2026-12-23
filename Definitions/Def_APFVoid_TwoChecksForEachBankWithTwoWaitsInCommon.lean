/-
name: APFVoid_TwoChecksForEachBankWithTwoWaitsInCommon
title: Two checks for each bank with two waits in common
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Drive, contact, cost, clock, raw, test, tap, ask, pulse, bit, bank, row, run. Each check may use its bit, turn it over or ignore it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree

set_option autoImplicit false

noncomputable section

namespace Astra.RailPulse096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source kept state W)

open HeldPortGate (applyWire acted)

open UnitSeats096 (Seat)

open FamilyFlight096 (Plan Row Clock loadRow delay elapsed)

open LocalFlights096 (waiting rail resetListed)

open PortGate093 (flag)

/-- Both rails are offered the same two flight lengths. Their switches can
    interpret the local truth value in any way, independently. -/
structure Drive where
  wait : Bool → ℕ
  gate : Bool → Bool → Bool

def contact (s : Seat) (j : Bool) : Bool := s == (if j then 2 else 0)

def cost (d : Drive) (j x : Bool) := d.wait (d.gate j x)

def clock (d : Drive) (s : Seat) :=
  cost d false (contact s false) + cost d true (contact s true)

def raw (i : Fin 2) (j : Bool) := rail i (if j then 7 else 3)

def test (i : Fin 2) (j x : Bool) : Expr := if x then raw i j else .cross (raw i j)

def tap (i : Fin 2) (j x : Bool) : Wire twoModulators.dims :=
  (fun _ => test i j x,fun k => .var (2+k.val))

def ask (i : Fin 2) (j x : Bool) : W :=
  .cons (.marks (0,0) (.wire twoModulators (tap i j x))) (.single (.marks (0,0) (.read twoModulators 0)))

def pulse (d : Drive) (i : Fin 2) (j x : Bool) : W :=
  ((ask i j x).append (applyWire resetListed)).append (EmissionMultiplicity.run (cost d j x))

def bit (p : Row) (i : Fin 2) (j : Bool) := contact (if i=0 then p.1 else p.2) j

def bank (d : Drive) (p : Row) (i : Fin 2) :=
  (pulse d i false (bit p i false)).append (pulse d i true (bit p i true))

def row (d : Drive) (p : Row) :=
  (((loadRow p).append (bank d p 0)).append (bank d p 1)).append HeldRoute096.clean

def run (d : Drive) : Plan → W
  | [] => EmissionMultiplicity.serviceRun 2
  | p::ps => (run d ps).append (row d p)

end Astra.RailPulse096
