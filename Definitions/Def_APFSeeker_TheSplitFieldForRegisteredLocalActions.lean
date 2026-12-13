/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSplitFieldForRegisteredLocalActions
title: Split field in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitField146.lean and its original source and build records.
statement: Defines split field data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_identity_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open TwoWaysGrid (JField pairF onlyAtJ tickFirst)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote closed)

namespace Seeker.Split146

def pre (m : Seeker.Contact.Memory) := afterLap true (afterLap true (closed m))

def joint : TwoWays.Joint2 := (⟨32,0,0,0⟩,⟨0,0,-32,0⟩)

def lapField (f : JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 f))

def sourceJoint : TwoWays.Joint2 := (⟨0,0,0,-16⟩,⟨0,16,0,0⟩)

def whereAt : Bool → V3 | true => site | false => remote

def key (axis : Bool) := TiedGrid.wayRec axis (0,0) (whereAt axis) true

def packetKey (axis : Bool) : Rec gTwo := Sum.inl (key axis)

def make (axis : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) axis (whereAt axis) true)

def check (axis : Bool) : Fr gTwo gTwo := .grid _ (.rd (0,0) axis (whereAt axis) true)

def gain (axis : Bool) (r : Room) := act (make axis) r

def endpoint (m : Seeker.Contact.Memory) := gain false (gain true (pre m))

def leftPacket (p : V3) : Num4 := if p = site then ⟨32,0,0,0⟩ else ⟨0,0,0,0⟩

def rightPacket (q : V3) : Num4 := if q = remote then ⟨1,0,0,0⟩ else ⟨0,0,0,0⟩

end Seeker.Split146
