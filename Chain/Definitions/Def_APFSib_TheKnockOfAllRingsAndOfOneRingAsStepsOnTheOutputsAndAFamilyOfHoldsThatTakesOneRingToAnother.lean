/-
name: APFSib_TheKnockOfAllRingsAndOfOneRingAsStepsOnTheOutputsAndAFamilyOfHoldsThatTakesOneRingToAnother
title: The knock of all rings and of one ring as steps on the outputs and a family of holds that takes one ring to another
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: swapAll, swapOne, signOne, Takes. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock
import Theorems.Thm_APFSib_A_context_in_one_piece_under_a_finite_group_of_its_holds_with_one_reading_that_two_knocks_do_not_bring_back_is_held_rings_and_its_holds_span_all_that_goes_with_the_knock

set_option autoImplicit false

namespace APFSib.OneSentence

open Matrix APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.EnoughHolds

variable {n : ℕ}

/-- The common knock of `n` rings: each output takes the other's place, turned over at the first. -/
def swapAll (n : ℕ) : Equiv.Perm (Fin n × Bool) := ⟨fun p => (p.1, !p.2), fun p => (p.1, !p.2), fun p => by simp, fun p => by simp⟩

/-- One ring's own knock: that ring's two outputs change over and the rest stay. -/
def swapOne (r : Fin n) : Equiv.Perm (Fin n × Bool) :=
  ⟨fun p => if p.1 = r then (p.1, !p.2) else p, fun p => if p.1 = r then (p.1, !p.2) else p,
    fun p => by by_cases h : p.1 = r <;> simp [h, Prod.ext_iff], fun p => by by_cases h : p.1 = r <;> simp [h, Prod.ext_iff]⟩

/-- Where a ring's own knock turns over. -/
def signOne (r : Fin n) : Fin n × Bool → Bool := fun p => decide (p.1 = r) && !p.2

variable {ι : Type*} [Group ι]

/-- Some hold the context has takes the place of ring `r` to that of ring `r'`. -/
def Takes (φ : ι →* Matrix (Fin n × Bool) (Fin n × Bool) ℝ) (r r' : Fin n) : Prop :=
  ∃ g ρ t, φ g = stepMat ρ t ∧ (ρ (r, false)).1 = r'

end APFSib.OneSentence
