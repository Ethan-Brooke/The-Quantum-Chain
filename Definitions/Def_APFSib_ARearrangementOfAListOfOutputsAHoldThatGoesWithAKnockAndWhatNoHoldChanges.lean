/-
name: APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges
title: A rearrangement of a list of outputs, a hold that goes with a knock, and what no hold changes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 tested (Closet sib/Research/Held_rings_tested_2026-12-23), 23 December 2026, 17:45. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: turn, TwiceIsOver, GoesWith, sg, NoHoldChanges, OnlyANumber, knockAndBack. For a knock that moves the outputs and turns some over.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOutputsOfAContextOfNHeldRingsARearrangementTheCommonKnockARingPermutationWithEachRingKnockedAndTheRingsPhases

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

/-- A rearrangement of a list of outputs: place `p` takes the output at `π p`, turned over where `s p`. -/
def turn (π : Equiv.Perm S) (s : S → Bool) (o : S → Bool) : S → Bool := fun p => xor (o (π p)) (s p)

/-- The knock done twice turns every output over. -/
def TwiceIsOver (π : Equiv.Perm S) (s : S → Bool) : Prop := ∀ o p, turn π s (turn π s o) p = !(o p)

/-- A hold of the context: a rearrangement that goes with the common knock. -/
def GoesWith (π : Equiv.Perm S) (s : S → Bool) (ρ : Equiv.Perm S) (t : S → Bool) : Prop :=
  ∀ o, turn ρ t (turn π s o) = turn π s (turn ρ t o)

def sg (b : Bool) : ℝ := if b then -1 else 1

/-- A two-ended reading of the outputs, `∑ A p q x_p x_q` with `x_p` the sign of output `p`, that no hold changes. -/
def NoHoldChanges (π : Equiv.Perm S) (s : S → Bool) (A : S → S → ℝ) : Prop :=
  ∀ ρ t, GoesWith π s ρ t → ∀ p q, A (ρ p) (ρ q) = sg (t p) * sg (t q) * A p q

/-- It is only a number: the same for each output, and nothing across two. -/
def OnlyANumber (A : S → S → ℝ) : Prop := ∃ c : ℝ, (∀ p, A p p = c) ∧ ∀ p q, p ≠ q → A p q = 0

/-- The knock taken with its walk back: a reading no hold changes. -/
noncomputable def knockAndBack [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) (p q : S) : ℝ :=
  (if π p = q then sg (s p) else 0) + (if π q = p then sg (s q) else 0)

end APFSib.RingsFromTheKnock
