/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheFusedTapForModulatorIdentification
title: Fused tap in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, FusedTap150.lean and its original source and build records.
statement: Defines fused tap data for modulator identification, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_split_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_tap_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFMark.Inside

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Split150 (tick ringWire)

namespace Seeker.FusedTap150

def uncross : Expr → Expr
  | .cross e => e
  | e => e

def opens (k : Fin 2) (mask : Fin 18 → Bool) : Prop :=
  ∀ j, mask j = true → ∃ e, (ringWire k).2 j = .cross e

def startWire (k : Fin 2) (mask : Fin 18 → Bool) : Wire twoModulators.dims :=
  ((ringWire k).1, fun j => if mask j then uncross ((ringWire k).2 j) else (ringWire k).2 j)

def closeWire (mask : Fin 18 → Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if mask j then .cross (.var (2+j.val)) else .var (2+j.val))

def start (k : Fin 2) (mask : Fin 18 → Bool) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (startWire k mask))

def close (mask : Fin 18 → Bool) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (closeWire mask))

def sensors : List (Fin 18) → Word Fr gTwo gTwo
  | [] => .nil _
  | j :: js => (Tap150.test j).append (sensors js)

def observe (k : Fin 2) (mask : Fin 18 → Bool) (js : List (Fin 18)) : Word Fr gTwo gTwo :=
  .cons (start k mask) ((sensors js).append (.single (close mask)))

def port (k : Fin 2) (i : Fin 8) : Fin 18 :=
  if k = 0 then ⟨1+i.val,by omega⟩ else ⟨10+i.val,by omega⟩

def gateMask (k : Fin 2) (want : Fin 8 → Bool) (j : Fin 18) : Bool :=
  decide (∃ i : Fin 8, port k i = j ∧ want i = false)

end Seeker.FusedTap150
