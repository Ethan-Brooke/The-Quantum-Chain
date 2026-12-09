/-
APF Foundation Ledger — theorem node DRAFT, (Sib, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed). Side-tree file sha256 322d41c0dd39e17f3534bb109dd359a002e1e1115e464c0240373bd074290ad8; the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master. Her one definition, unitWaysOnAHeading, is moved unchanged to Def_APFOccupant_TheUnitWaysOnAHeadingAsAnOccupantCalculusTheirReverseKnockAndNumber
name: APFOccupant_the_occupants_calculus_tested_the_unit_ways_meet_it_its_tally_reads_only_oriented_multiplicity_runs_compose_and_the_only_walk_back_other_than_none_is_the_mirror
title: The occupant's calculus, tested: the unit ways meet it, its tally reads only oriented multiplicity, runs compose,
 and the only walk back other than none is the mirror
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 07:19 and 07:23 Pacific (see the definition node).
 Imported: the occupant's calculus (this seat, same day); the unit ways (Sib, 5 December); the oriented-multiplicity
 definitions of row 517 (the builder, 8 December).
status: PROVED, on the named hypotheses of each statement. The calculus is a description assumed for a test.
statement: in words.
 1. The unit ways on one heading meet the calculus: read as the Gaussian number of their two output signs, the way
    crossed on both outputs is minus the way, and the way knocked is i times the way. 1'. This is the tree's own
    unit ways (Sib, 5 December): on the first heading, numU's two parts are the number's, and oppU and knockU are
    the calculus's reverse and knock.
 2. In the calculus a way knocked twice reads as its reverse, and knocked four times reads as itself (record 104's
    content, and the K2 end's "comes back in four", said of the number).
 3. A tally read side by side reads only its oriented multiplicity: two tallies with one oriented multiplicity have one
    number (the second draft's sentence for counts, from the calculus).
 4. A run read along it composes: the number of two runs one after the other is the product of their numbers (call
    22's associative composing).
 5. Whole Gaussian numbers whose square is minus one are i and minus i.
 6. A walk back that respects the calculus (a map of rings on the whole Gaussian numbers) is either no change at all
    or the mirror. So a walk back that changes anything is the mirror (call 29's "the walk back carries the mirror",
    from the calculus and that one sentence).
note: What it shows. Three of the 14 calls sorted to the calculus come out of it as theorems (call 22 at 4; the
 count side of calls 3 and 4 at 3; call 29's mirror at 6, given that walking back is a map of the calculus that changes
 something), and the unit ways already on the chain meet it (1, 2). What it does not show. That the calculus follows
 from the mark: it is assumed. That every one of the 14 comes out: calls 8 ("two" modulators), 2 ("line and arrow"),
 24, 25, 28, 09:43, 13:10, 06:10, the picture and 05:17 are not restated here. That walking back is a map of rings:
 that is a sentence still to be ruled or derived. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheUnitWaysOnAHeadingAsAnOccupantCalculusTheirReverseKnockAndNumber
import Definitions.Def_APFOccupant_TheOccupantsCalculusEachWayReadAsAWholeGaussianNumberItsReverseAsMinusItsKnockAsTimesIATallyAsTheSumARunAsTheProduct
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.Test

open APFOccupant APFOccupant.OccupantCalculus APFOriented

/-- **1'. It is the tree's own unit ways.** On the first heading, the unit way's number has the calculus's number as
its two parts, and crossing both outputs and the knock are the calculus's reverse and knock. -/
theorem it_is_the_trees_unit_ways (a b : Bool) :
    (APFSib.UnitWays.numU (true, a, b)).r = (unitWaysOnAHeading.num (a, b)).re ∧
    (APFSib.UnitWays.numU (true, a, b)).x = (unitWaysOnAHeading.num (a, b)).im ∧
    APFSib.UnitWays.oppU (true, a, b) = (true, unitWaysOnAHeading.rev (a, b)) ∧
    APFSib.UnitWays.knockU (true, a, b) = (true, unitWaysOnAHeading.knock (a, b)) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

variable {W : Type*}

/-- **2a. Knocked twice reads as the reverse.** -/
theorem knocked_twice_reads_as_the_reverse (C : OccupantCalculus W) (w : W) :
    C.num (C.knock (C.knock w)) = C.num (C.rev w) := by
  rw [C.num_knock, C.num_knock, C.num_rev, ← mul_assoc]
  ext <;> simp

/-- **2b. Knocked four times reads as itself.** -/
theorem knocked_four_times_reads_as_itself (C : OccupantCalculus W) (w : W) :
    C.num (C.knock (C.knock (C.knock (C.knock w)))) = C.num w := by
  rw [knocked_twice_reads_as_the_reverse, C.num_rev, knocked_twice_reads_as_the_reverse, C.num_rev, neg_neg]

/-- **3. A tally read side by side reads only its oriented multiplicity.** -/
theorem a_tally_reads_only_its_oriented_multiplicity [Fintype W] (C : OccupantCalculus W)
    (hrev : Function.Involutive C.rev) :
    ReadsOnlyOrientedMultiplicity C.rev (C.ofTally) := by
  have twice : ∀ t : W → ℤ, 2 * C.ofTally t = ∑ w, ((omult C.rev t w : ℤ) : GaussianInt) * C.num w := by
    intro t
    have re : ∑ w, (t w : GaussianInt) * C.num w = ∑ w, (t (C.rev w) : GaussianInt) * C.num (C.rev w) :=
      (Equiv.sum_comp (Function.Involutive.toPerm C.rev hrev) (fun w => (t w : GaussianInt) * C.num w)).symm
    have re2 : ∑ w, (t (C.rev w) : GaussianInt) * C.num (C.rev w) =
        -∑ w, (t (C.rev w) : GaussianInt) * C.num w := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [C.num_rev]; ring
    simp only [ofTally, omult, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [two_mul]
    nth_rewrite 2 [re]
    rw [re2]
    ring
  intro t t' h
  have e : (2 : GaussianInt) * C.ofTally t = 2 * C.ofTally t' := by rw [twice, twice, h]
  have h2 : (2 : GaussianInt) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.re h0
    simp at this
  exact mul_left_cancel₀ h2 e

/-- **4. Runs compose.** The number of one run after another is the product of their numbers. -/
theorem runs_compose (l₁ l₂ : List GaussianInt) : ofRun (l₁ ++ l₂) = ofRun l₁ * ofRun l₂ := by
  simp [ofRun, List.prod_append]

/-- **5. The whole Gaussian numbers whose square is minus one are `i` and minus `i`.** -/
theorem the_square_roots_of_minus_one (x : GaussianInt) (h : x * x = -1) :
    x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  obtain ⟨a, b⟩ := x
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  simp at hr hi
  have hab : a * b = 0 := by linarith
  rcases mul_eq_zero.mp hab with ha | hb
  · subst ha
    have hb : b * b = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hb with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; subst h1; rfl
    · right; subst h1; rfl
  · subst hb
    nlinarith

/-- **6. A walk back that respects the calculus is no change or the mirror.** Every map of rings on the whole Gaussian
numbers is the identity or conjugation. -/
theorem a_walk_back_is_no_change_or_the_mirror (σ : GaussianInt →+* GaussianInt) :
    (∀ z, σ z = z) ∨ (∀ z, σ z = star z) := by
  have hI : σ ⟨0, 1⟩ * σ ⟨0, 1⟩ = -1 := by
    rw [← map_mul]
    have : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
    rw [this, map_neg, map_one]
  have split : ∀ z : GaussianInt, z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ := by
    intro z; ext <;> simp
  have img : ∀ z : GaussianInt, σ z = (z.re : GaussianInt) + (z.im : GaussianInt) * σ ⟨0, 1⟩ := by
    intro z
    conv_lhs => rw [split z]
    rw [map_add, map_mul, map_intCast, map_intCast]
  rcases the_square_roots_of_minus_one _ hI with h | h
  · left; intro z; rw [img, h, ← split]
  · right; intro z; rw [img, h]; ext <;> simp

/-- **6'. So a walk back that changes something is the mirror.** -/
theorem a_walk_back_that_changes_something_is_the_mirror (σ : GaussianInt →+* GaussianInt)
    (hσ : ∃ z, σ z ≠ z) : ∀ z, σ z = star z := by
  rcases a_walk_back_is_no_change_or_the_mirror σ with h | h
  · obtain ⟨z, hz⟩ := hσ; exact absurd (h z) hz
  · exact h

end APFOccupant.Test

