/-
name: APFSib_WhenTwoMarksOfARingAreJoined
title: When two marks of a ring are joined
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 21:28 Pacific (MSG Sib 655); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. JoinedIn: one of the two marks reads the other.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_half_turn_is_one_renaming_of_the_drawing_taking_the_first_held_state_to_the_third_the_two_moments_at_one_input_alike
import Definitions.Def_APFSib_TheSolidOfTheRingOfEightItsCornersEdgesFacesMirrorsAndTheRingTurnedAbout
import Theorems.Thm_APFSib_the_eight_marks_of_E4_and_their_joins_are_a_tetrahedron_with_two_corners_cut_off_its_two_mirrors_turn_every_arrow_about_and_the_ring_turned_about_counts_the_other_way

set_option autoImplicit false

namespace APFSib.Solid

open APFSib.EightMarks

/-- Two marks of a ring are joined when one reads the other. -/
def JoinedIn {n : ℕ} (w : Net n) (i j : Fin n) : Prop := some j ∈ w i ∨ some i ∈ w j

instance {n : ℕ} (w : Net n) (i j : Fin n) : Decidable (JoinedIn w i j) := by unfold JoinedIn; infer_instance

end APFSib.Solid
