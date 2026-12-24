/-
name: APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock
title: A step on a list of outputs as a table and a finite group of holds that go with one common knock
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: stepMat, Holds. Each with its way back.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
import Definitions.Def_APFSib_AFamilyOfStepsThatLeavesAContextOnePiece
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes
import Theorems.Thm_APFSib_A_finite_family_of_steps_with_their_ways_back_that_makes_a_context_one_piece_makes_its_way_round_a_quarter_turn_and_has_every_complex_matrix_among_its_weighted_sums

set_option autoImplicit false

namespace APFSib.OneSentence

open Matrix APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.EnoughHolds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A step on the listed outputs, as a table: output `p` takes the output at `ρ p`, turned over where `t p`. -/
def stepMat (ρ : Equiv.Perm S) (t : S → Bool) : Matrix S S ℝ := fun p q => if ρ p = q then sg (t p) else 0

/-- **The holds a context has:** finitely many, one after another and each with its way back, every one a rearrangement of the listed
outputs, each turned over or not. The common knock is one of them, and goes with each. No other step is supposed to be there. -/
structure Holds (ι : Type*) [Group ι] (π : Equiv.Perm S) (s : S → Bool) where
  φ : ι →* Matrix S S ℝ
  steps : ∀ g, ∃ ρ t, φ g = stepMat ρ t
  knock : ∃ k, φ k = stepMat π s
  common : ∀ g, φ g * stepMat π s = stepMat π s * φ g

variable {ι : Type*} [Group ι] {π : Equiv.Perm S} {s : S → Bool}

end APFSib.OneSentence
