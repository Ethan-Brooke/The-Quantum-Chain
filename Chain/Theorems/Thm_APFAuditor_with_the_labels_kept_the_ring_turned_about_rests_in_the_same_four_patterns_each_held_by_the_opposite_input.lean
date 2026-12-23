/-
name: APFAuditor_with_the_labels_kept_the_ring_turned_about_rests_in_the_same_four_patterns_each_held_by_the_opposite_input
title: With the labels kept, the ring turned about rests in the same four patterns, each held by the opposite input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (270), Closet branch auditor/270-ec5471cc, 21 December 2026; research, carried under record 196.
 No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A pattern rests in the ring turned about under one input exactly when it rests in E4 under the other, and no pattern rests in
    both under the same input.
 2. So the rests of the ring turned about are the four rests, each at the opposite input.
note: The Auditor's precision on MSG Sib 655. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_eight_marks_of_E4_and_their_joins_are_a_tetrahedron_with_two_corners_cut_off_its_two_mirrors_turn_every_arrow_about_and_the_ring_turned_about_counts_the_other_way
import Definitions.Def_APFSib_TheSolidOfTheRingOfEightItsCornersEdgesFacesMirrorsAndTheRingTurnedAbout

set_option autoImplicit false

namespace Auditor270

open APFSib.Solid LawsOfForm

theorem opposite_input (a : Bool) (s : Fin 8 → Bool) :
    (backStep (!a) s = s ↔ eightStep a s = s) ∧
    ¬ (backStep a s = s ∧ eightStep a s = s) := by
  have key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let v : Fin 8 → Bool := ![b0,b1,b2,b3,b4,b5,b6,b7]
      (backStep (!a) v = v ↔ eightStep a v = v) ∧
      ¬ (backStep a v = v ∧ eightStep a v = v) := by decide +kernel
  have e : s = ![s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact key a _ _ _ _ _ _ _ _

theorem reverse_rests (a : Bool) (s : Fin 8 → Bool) :
    backStep a s = s ↔ ∃ k, input k = !a ∧ rest k = s := by
  have h := (opposite_input (!a) s).1
  rw [Bool.not_not] at h
  exact h.trans (the_rests (!a) s)

end Auditor270
