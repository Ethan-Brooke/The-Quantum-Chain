/-
name: APFBuilder_APassOfOneStepBetweenTwoTheBillOfARingAndTheNetOfARun
title: A pass of one step between two, the bill of a ring, and the net of a run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's question of 09:32, what physics says of what two hold together, and his word of 09:40, "proeed", to trying B06's bill; research, under record 196.
status: definitions only.
statement: in words.
 alike, price: how many of a ring's two outputs read alike at two turnings of it. pass, both: a step of the one with a step back of the other, and with a step of the other. signed, endOf, net: a run of steps and
 steps back of the two, where it ends, and the steps less the steps back. PassLeavesIt, ByTheNet: what they hold is as it was after a pass, or is fixed by the net.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Definitions.Def_APFBuilder_TheOneRingThatTwoHoldTogetherAndItsTwoOutputsOnEveryRun
import Theorems.Thm_APFBuilder_that_every_yes_or_no_held_changes_on_every_run_fails_for_one_occupant_with_two_rings_and_the_two_outputs_of_the_one_ring_two_hold_are_enough_for_the_sum

set_option autoImplicit false

namespace APFBuilder.ThePassAndTheBill

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold

variable {m n : ℕ} {X : Type*}

/-- how many of its two outputs read alike when a ring has turned `a` and when it has turned `b` -/
def alike (a b : ZMod 4) : ℕ := (Finset.univ.filter fun c : Bool => out c a = out c b).card

/-- the same, by how far apart the two are -/
def price (t : ZMod 4) : ℕ := if t = 0 then 2 else if t = 2 then 0 else 1

/-- the one gives a quarter and the other takes it: the first steps, and the second steps back -/
def pass : Turns m n := one₁ - one₂

/-- both step -/
def both : Turns m n := one₁ + one₂

/-- a step of one of the two: whose it is, and whether it is a step or a step back -/
def signed (p : Bool × Bool) : Turns m n := if p.2 then (if p.1 then one₁ else one₂) else -(if p.1 then one₁ else one₂)

/-- where a run of such steps leaves the two -/
def endOf (l : List (Bool × Bool)) : Turns m n := (l.map signed).sum

/-- the steps less the steps back, whoever took them -/
def net (l : List (Bool × Bool)) : ℤ := (l.map fun p => if p.2 then (1 : ℤ) else -1).sum

/-- A pass leaves what they hold as it was. -/
def PassLeavesIt (r : Turns m n → X) : Prop := ∀ x, held r (x + pass) = held r x

/-- What they hold after a run is fixed by the steps less the steps back. -/
def ByTheNet (r : Turns m n → X) : Prop := ∀ x l l', net l = net l' → held r (x + endOf l) = held r (x + endOf l')

end APFBuilder.ThePassAndTheBill
