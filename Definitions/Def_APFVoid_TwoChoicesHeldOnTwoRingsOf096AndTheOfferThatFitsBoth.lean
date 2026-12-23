/-
name: APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth
title: Two choices held on two rings of 096, and the offer that fits both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 leftN, rightN, settings, setRoom: how the two phases are set. pin, equalsBit, question, wire, guardWord, marked: the test of both. offer: the test and then the two laps.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ASlotOn096WhoseRouteIsPickedByAHeldPhase
import Theorems.Thm_APFVoid_on_096_a_held_phase_picks_the_route_of_each_slot_and_any_history_of_routes_picked_so_has_the_paid_futures_of_its_counts

set_option autoImplicit false

noncomputable section

namespace Astra.SideBySideRoutes096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators drawCell runWire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Astra.EmissionMultiplicity (W kept source)

open Astra.HeldRoute096 (phase clean)

open Astra.TwoRouteCounts096 (block advance aCount bCount room)

open Seeker.Frame194 (paired)

open Seeker.Prepare150 (knocks reached atPhase)

open Astra.PortGate093 (flag literal)

open Seeker.Interface149 (eight)

def leftN (b : Bool) : ℕ := if b then 1 else 3

def rightN (b : Bool) : ℕ := if b then 2 else 0

def settings (a b : Bool) : W := (knocks 0 (leftN a)).append (knocks 1 (rightN b))

def setRoom (a b : Bool) (s : Room) := reached 1 (rightN b) (reached 0 (leftN a) s)

def pin (k : Fin 2) : Expr := .var (2+(Seeker.Timed150.j k 3).val)

def equalsBit (k : Fin 2) (b : Bool) : Expr :=
  RelativeRead.eqE (pin k) (literal (eight (phase b) 3))

def question (a b : Bool) := RelativeRead.conjE (equalsBit 0 a) (equalsBit 1 b)

def wire (a b : Bool) : Wire twoModulators.dims :=
  (fun _ => question a b,fun j => .var (2+j.val))

def guardWord (a b : Bool) : W := .cons (.marks (0,0) (.wire twoModulators (wire a b)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def marked (a b : Bool) (s : Room) : Room := (s.1,runWire twoModulators.dims (wire a b) s.2)

def offer (x y : Bool) : W := ((guardWord x y).append clean).append ((block x).append (block y))

end Astra.SideBySideRoutes096
