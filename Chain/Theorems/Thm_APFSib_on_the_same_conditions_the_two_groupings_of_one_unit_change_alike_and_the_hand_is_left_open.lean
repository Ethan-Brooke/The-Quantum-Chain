/-
name: APFSib_on_the_same_conditions_the_two_groupings_of_one_unit_change_alike_and_the_hand_is_left_open
title: On the same conditions the two groupings of one unit change alike, and the hand is left open
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One ring of what two hold is turned as the whole is.
 2. On the conditions of the last file, on every ring where both groupings are live they change alike.
 3. Both turning the joint backward meets them too, so the hand is not said.
note: The conditions are named hypotheses; see the correction in the note of the file it imports. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_if_two_occupants_may_be_put_in_each_others_place_and_what_they_hold_is_fixed_by_their_two_numbers_a_turn_of_either_is_the_same_turn_of_it
import Theorems.Thm_APFAuditor_one_unit_in_all_three_places_turned_at_once_changes_the_two_groupings_alike_exactly_when_the_two_places_turn_alike
import Definitions.Def_APFSib_AnEncounterOfTwoOccupantsTheSameUpToRingNamesAndATurnAndNothingMore
import Definitions.Def_APFAuditor_TheTwoGroupingsOfOneUnitTakenThreeTimes

set_option autoImplicit false

namespace APFSib.Regroup

open APFSib.Liar APFSib.Joining APFSib.TwoLiars Auditor251

/-- One ring of what two hold is turned as the whole is. -/
theorem ring_turns {n : ℕ} (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (k : Fin n) : TurnsTheJoint (ring B k) :=
  ⟨t.1.imp (fun h z w => h z w k) (fun h z w => h z w k), t.2.imp (fun h z w => h z w k) (fun h z w => h z w k)⟩

/-- **The two ways of grouping one unit three times change alike.** On the premises of `the_same_way_round`, on every ring
where both groupings are live. -/
theorem the_two_groupings_change_alike {V : Type*} [DecidableEq V] {n : ℕ} (H : Encounter V n) (e : Either H)
    (s : SameInEvery H) (m : NothingMore H) (A A' : V)
    (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (holds : ∀ z w, H A z A' w (B z w)) (k : Fin n) (z : GaussianInt)
    (live : L (ring B k) z * R (ring B k) z ≠ 0) : Agrees (ring B k) z :=
  (diagonalIff (ring B k) (ring_turns B t k) z live).mpr
    fun x y => congrFun (the_same_way_round H e s m A A' B t holds x y) k

/-- **The hand is left open.** Both turning the joint backward is the same either way too, and its two groupings agree. -/
theorem the_hand_is_left_open :
    (∀ z w, bothBack z w = bothBack w z) ∧ TurnsTheJoint bothBack ∧ Agrees bothBack 1 ∧
      ¬ ∀ z w, bothBack z w = bothBack 1 1 * (z * w) := by
  refine ⟨fun z w => ?_, ⟨Or.inr fun z w => ?_, Or.inr fun z w => ?_⟩, ?_, fun h => ?_⟩
  · simp only [bothBack_apply]; ring
  · simp only [bothBack_apply, star_mul', star_i]; ring
  · simp only [bothBack_apply, star_mul', star_i]; ring
  · unfold Agrees L R; ext <;> simp [bothBack_apply, i]
  · have := congrArg Zsqrtd.im (h i 1); simp [bothBack_apply, i] at this

end APFSib.Regroup
