/-
name: APFBuilder_TheOneRingThatTwoHoldTogetherAndItsTwoOutputsOnEveryRun
title: The one ring that two hold together, and its two outputs on every run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, a test of the second of the two reasons that Sib's page of 08:37 gives for the sum; research, under record 196.
status: definitions only.
statement: in words.
 out: the two outputs of a ring that has turned so far. Endless: a run on which each of the two goes on taking its step. inTurn: the two in turn. JointRing: a ring that what they hold tells, turned a quarter by the
 first's step. RingHeld: each of its two outputs changes on every such run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoOccupantsWithAnyNumberOfRingsHoldAsTheWholeProfileOfAReading
import Theorems.Thm_APFSib_for_any_number_of_rings_each_what_two_hold_leaves_no_ring_a_side_exactly_when_it_is_every_sum_of_their_turns_or_every_difference_and_any_of_five_says_the_sum

set_option autoImplicit false

namespace APFBuilder.TheRingTheyHold

open APFSib.TheForkOnAnyRings

variable {m n : ℕ} {X : Type*}

/-- the two outputs of a ring that has turned `a` quarters from rest: the first is drawn at one and two, the second at two and three -/
def out (b : Bool) (a : ZMod 4) : Bool := if b then decide (a = 2 ∨ a = 3) else decide (a = 1 ∨ a = 2)

/-- a run on which each of the two goes on taking its step -/
def Endless (w : ℕ → Bool) : Prop := (∀ N, ∃ k, N ≤ k ∧ w k = true) ∧ ∀ N, ∃ k, N ≤ k ∧ w k = false

/-- the two in turn, the first to begin -/
def inTurn : ℕ → Bool := fun k => k % 2 == 0

/-- **The ring that the two hold together.** `ρ` says how far it has turned: that is told by what they hold, and the first's own step turns
it a quarter. -/
structure JointRing (r : Turns m n → X) (ρ : Turns m n → ZMod 4) : Prop where
  told : ∀ x y, held r x = held r y → ρ x = ρ y
  steps : ∀ x, ρ (x + one₁) = ρ x + 1

/-- **It is held:** each of its two outputs is a mark that changes, on every run on which each of the two goes on taking its step. -/
def RingHeld (ρ : Turns m n → ZMod 4) : Prop := ∀ x w, Endless w → ∀ b, ∃ k, out b (ρ (x + after w k)) ≠ out b (ρ x)

end APFBuilder.TheRingTheyHold
