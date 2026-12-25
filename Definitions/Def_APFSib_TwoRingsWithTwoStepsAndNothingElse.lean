/-
name: APFSib_TwoRingsWithTwoStepsAndNothingElse
title: Two rings with two steps and nothing else
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: stepU, stepZ, sixteen, told. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more

set_option autoImplicit false

namespace APFSib.StandsFor

open APFSib.EveryContext APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWordsSpread APFSib.K1Experiments Matrix

open APFOccupant.RingWords (P)

open APFSib.K2OnTheOccupant (holdsOf a_run_does_what_its_matrix_does ract_app)

/-- the two steps, as runs of ring moves -/
def stepU : List (RMove 2) := [.knock 0, .exch (Equiv.swap 0 1)]

def stepZ : List (RMove 2) := [.knock 1, .knock 1]

/-- two rings with these two steps, and nothing else -/
def sixteen : Context 2 where
  X := Outs 2
  reads := id
  every := fun o => ⟨o, rfl⟩
  Step := Bool
  does b o := doneTo (holdsOf (if b then stepU else stepZ)) o

/-- what a list of the two steps is, as a run of ring moves -/
def told : List Bool → List (RMove 2)
  | [] => []
  | b :: u => told u ++ (if b then stepU else stepZ)

end APFSib.StandsFor
