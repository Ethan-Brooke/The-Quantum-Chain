/-
name: APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives
title: The two-port relay mounted at the inlet of writer 093, its settings, and the field each gives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. Setting, lane, mix, output, route, drive: the settings, and the relay on a lane, a number, a joint, a field and a room.
 2. amplitude, goalField: the value asked for, and the field asked for.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoKindsOfFieldAWordCanReachBeforeTheWriter
import Theorems.Thm_APFVoid_at_any_price_a_native_preparation_that_keeps_the_reference_leaves_the_second_port_empty_and_the_writer_shut

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.InletRelay093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open Seeker.Dispatch (Room)

open Astra.PortFlight093

inductive Setting where | bypass | like | opposed deriving DecidableEq

/-- Use the two spatial addresses as the two headings of each relay. This
    assignment of addresses is the proposed apparatus wiring. -/
def lane (left right : ℤ × ℤ) := MarkWorld.relay ⟨left.1,left.2,right.1,right.2⟩

def mix (l r : Num4) (left : Bool) : Num4 :=
  let u := lane (l.r,l.x) (r.r,r.x)
  let v := lane (l.y,l.z) (r.y,r.z)
  if left then ⟨u.r,u.x,v.r,v.x⟩ else ⟨u.y,u.z,v.y,v.z⟩

def output (s : Setting) (l r : TwoWays.Joint2) : TwoWays.Joint2 × TwoWays.Joint2 :=
  let a := (mix l.1 r.1 true,mix l.2 r.2 true)
  let b := (mix l.1 r.1 false,mix l.2 r.2 false)
  match s with
  | .bypass => (l,r)
  | .like => (a,b)
  | .opposed => (a,turnJ (turnJ b))

def route (s : Setting) (F : JField) : JField := fun p q =>
  let out := output s (F site (port93 false)) (F site (port93 true))
  if p = site ∧ q = port93 false then out.1 else
  if p = site ∧ q = port93 true then out.2 else F p q

def drive (s : Setting) (x : Room) : Room := ((x.1.1,route s x.1.2),x.2)

def amplitude : Setting → ℤ | .bypass => 0 | .like => 4 | .opposed => -4

def goalField (s : Setting) : JField := APFOne.WriterBoundary.addField (Seeker.Coupling.source false)
  (APFOne.WriterBoundary.addField (packet false 4) (packet true (amplitude s)))

end Astra.InletRelay093
