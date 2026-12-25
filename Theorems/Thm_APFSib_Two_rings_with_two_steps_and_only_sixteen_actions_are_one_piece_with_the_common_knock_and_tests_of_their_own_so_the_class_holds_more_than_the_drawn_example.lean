/-
name: APFSib_Two_rings_with_two_steps_and_only_sixteen_actions_are_one_piece_with_the_common_knock_and_tests_of_their_own_so_the_class_holds_more_than_the_drawn_example
title: Two rings with two steps and only sixteen actions are one piece with the common knock and tests of their own so the class holds more than the drawn example
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The two steps are those of Auditor 331. The plain exchange of the two rings is not among the sixteen.
 Proved here: told_does, told_is_there, matU, matZ, sixteen_is_in_the_class.
note: Sib 699, passed by Auditor 334. Two contexts of as many rings are compared, at least one ring, on lists of readings that agree: the shares of whole bills and the densities left, against some whole number of times the reference. A match is not the same run and does not cost the same. The comparison is on a blank page. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoRingsWithTwoStepsAndNothingElse
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples

set_option autoImplicit false

namespace APFSib.StandsFor

open APFSib.EveryContext APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWordsSpread APFSib.K1Experiments Matrix

open APFOccupant.RingWords (P)

open APFSib.K2OnTheOccupant (holdsOf a_run_does_what_its_matrix_does ract_app)

theorem told_does (u : List Bool) (o : Outs 2) : sixteen.run u o = doneTo (holdsOf (told u)) o := by
  induction u generalizing o with
  | nil => rfl
  | cons b u ih =>
    have c : sixteen.run (b :: u) o = sixteen.run u (doneTo (holdsOf (if b then stepU else stepZ)) o) := List.foldl_cons ..
    refine c.trans ((ih _).trans ?_)
    apply APFSib.K2OnTheOccupant.phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, told, ract_app, mulVec_mulVec]

theorem told_is_there (u : List Bool) : told u ∈ holdsIn sixteen := by
  obtain ⟨H, hH⟩ := DrawnOccupant.a_word_is_one_hold (told u)
  exact ⟨u, what_rearranges_is_a_hold sixteen H fun x => (told_does u x).trans (hH x), fun x => told_does u x⟩

theorem matU : ract stepU = !![0, Complex.I; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [stepU, ract, rmat, APFOccupant.RingWords.D, P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

theorem matZ : ract stepZ = !![1, 0; 0, -1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [stepZ, ract, rmat, APFOccupant.RingWords.D, Matrix.mul_apply, Matrix.diagonal_apply]

/-- **Sixteen actions are enough to be in the class.** -/
theorem sixteen_is_in_the_class : InClass sixteen := by
  refine ⟨⟨told [true, true], told_is_there _, ?_⟩, own_tests_exactly_when_reached.2 ?_, fun K hK => ?_⟩
  · simp only [told, if_true, List.nil_append]
    rw [ract_app, matU]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro o
    have : ∀ o : Outs 2, ∃ u ∈ ([[], [true], [false], [true, true], [true, false], [false, true], [true, true, true], [true, true, false], [true, false, true], [false, true, false], [true, true, true, true], [true, true, true, false],
        [true, true, false, true], [true, false, true, false], [true, true, true, true, false], [true, true, false, true, false]] : List (List Bool)),
        doneTo (holdsOf (told u)) (fun _ => true) = o := by decide
    obtain ⟨u, _, e⟩ := this o
    exact ⟨told u, told_is_there u, e⟩
  · have z := hK _ (told_is_there [false])
    have u := hK _ (told_is_there [true])
    simp only [told, if_true, List.nil_append] at z u
    rw [show ract (if false = true then stepU else stepZ) = ract stepZ from rfl, matZ] at z
    rw [matU] at u
    have z1 := congrFun (congrFun z 0) 1
    have z2 := congrFun (congrFun z 1) 0
    have u1 := congrFun (congrFun u 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at z1 z2 u1
    have a : K 0 1 = 0 := by have : (2 : ℂ) * K 0 1 = 0 := by linear_combination z1
                             exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have b : K 1 0 = 0 := by have : (2 : ℂ) * K 1 0 = 0 := by linear_combination -z2
                             exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    refine ⟨K 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, u1]

end APFSib.StandsFor
