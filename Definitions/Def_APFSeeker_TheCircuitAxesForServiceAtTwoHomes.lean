/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheCircuitAxesForServiceAtTwoHomes
title: Circuit axes in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, CircuitAxes145.lean and its original source and build records.
statement: Defines circuit axes data for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_circuit_network_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.CircuitAxes145

open Seeker.Incidence139 (Place sparse squareFlux sparseAt)

open Seeker.CircuitNetwork141 (perimeter sameSquare)

open APFOne.TilingUnderH (tubeArray corner)

open APFOne.TubesInSpace (up)

open Relation (ReflTransGen)

abbrev Colour := Bool × Bool × Bool

def colour (p : Place) : Colour :=
  (decide ((p.1 / 2) % 2 = 1), decide ((p.2.1 / 2) % 2 = 1), decide (p.2.2 % 2 = 1))

def anchor (c : Colour) : Place :=
  ((if c.1 then 2 else 0), (if c.2.1 then 2 else 0), (if c.2.2 then 1 else 0))

def addMask (c d : Colour) : Colour :=
  (xor c.1 d.1, xor c.2.1 d.2.1, xor c.2.2 d.2.2)

abbrev orbit (a b c : Colour) : Prop :=
  c = (false,false,false) ∨ c = a ∨ c = b ∨ c = addMask a b

def neighbour (p q : Place) : Prop :=
  ∃ j, q = up j p ∨ p = up j q

def contact (p q : Place) : Prop :=
  neighbour p q ∧ ¬ sameSquare (squareFlux sparse) p q

def oneBit (a b : Colour) : Prop :=
  b = a ∨ b = addMask a (true,false,false) ∨ b = addMask a (false,true,false) ∨
    b = addMask a (false,false,true)

abbrev Walk :=
  ReflTransGen (fun x y => perimeter (squareFlux sparse) x y ∨ contact x y)

end Seeker.CircuitAxes145
