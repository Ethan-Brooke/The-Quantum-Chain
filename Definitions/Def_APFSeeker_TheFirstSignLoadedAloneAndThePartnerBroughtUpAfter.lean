/-
name: APFSeeker_TheFirstSignLoadedAloneAndThePartnerBroughtUpAfter
title: The first sign loaded alone and the partner brought up after
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: partner, launch, matchWire, finish. And a wire for each answer.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Real.Basic
import Definitions.Def_APFSeeker_TheComparisonOf370FromAnySourceOfTheBit
import Theorems.Thm_APFSeeker_The_guard_the_paid_futures_and_the_field_give_one_and_the_same_bit_and_with_it_the_ordered_reading_is_the_only_one_that_fits_at_every_precision

set_option autoImplicit false

noncomputable section

namespace Seeker.Guard374

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open Seeker.Link371 (seat)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial held settingWire setting)

open LawsOfForm

def partner (y : Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j =>
    if j.val < 9 then .var (2+j.val) else (settingWire false y).2 j)

def launch (x : Bool) : W := (applyWire resetWire).append (setting x false)

def matchWire (b : Bool) : Wire twoModulators.dims :=
  (fun _ => if b then .cross (HeldPortGate.question 1) else HeldPortGate.question 1,
    fun _ => .blank)

def finish (y b : Bool) : W :=
  .cons (.marks (0,0) (.wire twoModulators (partner y)))
  (.cons (.marks (0,0) (.wire twoModulators (matchWire b)))
  (.cons (.marks (0,0) (.read twoModulators 0)) HeldRoute096.clean))

end Seeker.Guard374
