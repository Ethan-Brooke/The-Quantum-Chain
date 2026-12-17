/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_at_the_K4_end_the_opposite_sense_is_exactly_one_ways_two_outputs_read_the_other_way_round_so_reading_each_way_in_its_own_order_gives_the_fold
title: At the K4 end, the opposite sense is exactly one way's two outputs read the other way round; so reading each way
 in its own order gives the fold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 05:23 Pacific: "Yes", to Auditor 204's next step for Sib: bind the joint carrier
 and both members' knocks to the occupant's own ordered outputs, independently of pairOf. Auditor 204 item 3: the
 installed sentence fixes the order of an occupant's outputs and the hand of its own knock; extending it to every
 member's knock needs a compatibility law; the reading (a+d)+i(c-b) has the first knock +i and the second -i. The
 basement as installed: "The raw form of the occupant has one orientation, the same in every occupant: it reads its
 two outputs the same way round." Built on row 556 (the raw joint's blocks, the two ways' knocks, the fold).
status: theorems on supplied definitions (row 556). Research under record 196; no count change.
statement: in words. On one block of the raw joint (coordinates on 1x1, ix1, 1xi, ixi; the first way on the left):
 1. Reading the second way's two outputs the other way round (1 and i on the right exchanged) commutes with the first
    way's knock and turns the second way's knock into its reverse: the opposite quarter turn.
 2. The fold, read with the second way's outputs the other way round, is i times the conjugate fold. It takes the
    first knock to i and the second to -i.
 3. So every additive reading with the knocks of opposite sense is the fold read with one way's two outputs the other
    way round, times a constant.
 4. Read with both ways' outputs the other way round, the fold takes both knocks to -i: the turn is shared, with the
    other hand.
 5. So, among additive readings: the two knocks have one sense exactly when both ways are read in the same order
    relative to their own, and the sense is i exactly when that order is each way's own.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace APFSib.OutputOrder

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

/-- 1. The second way's outputs read the other way round commute with the first way's knock. -/
theorem the_second_ways_outputs_read_the_other_way_round_commute_with_the_first_knock (x : Joint) :
    (fun y : Joint => (⟨y.c, y.d, y.a, y.b⟩ : Joint)) (knockA x) =
      knockA ((fun y : Joint => (⟨y.c, y.d, y.a, y.b⟩ : Joint)) x) := by
  ext <;> simp [knockA]

/-- 1. Read the other way round, the second way's knock is its reverse: the opposite quarter turn. -/
theorem read_the_other_way_round_the_second_ways_knock_is_the_opposite_quarter_turn (x : Joint) :
    (fun y : Joint => (⟨y.c, y.d, y.a, y.b⟩ : Joint)) (knockB x) =
      neg (knockB ((fun y : Joint => (⟨y.c, y.d, y.a, y.b⟩ : Joint)) x)) := by
  ext <;> simp [knockB, neg]

/-- 2. The fold read with the second way's outputs the other way round is i times the conjugate fold. -/
theorem the_fold_with_the_second_ways_outputs_the_other_way_round_is_i_times_the_conjugate_fold (x : Joint) :
    fold ⟨x.c, x.d, x.a, x.b⟩ = ⟨0, 1⟩ * ⟨x.a + x.d, x.b - x.c⟩ := by
  ext <;> simp [fold, add_comm]

/-- 2. It takes the first knock to i and the second to -i. -/
theorem the_fold_with_the_second_ways_outputs_the_other_way_round_takes_the_knocks_to_i_and_minus_i (x : Joint) :
    fold ⟨(knockA x).c, (knockA x).d, (knockA x).a, (knockA x).b⟩ = ⟨0, 1⟩ * fold ⟨x.c, x.d, x.a, x.b⟩ ∧
      fold ⟨(knockB x).c, (knockB x).d, (knockB x).a, (knockB x).b⟩ = ⟨0, -1⟩ * fold ⟨x.c, x.d, x.a, x.b⟩ := by
  constructor <;> (ext <;> simp [fold, knockA, knockB] <;> ring)

/-- 3. Every additive reading with the knocks of opposite sense is the fold read with the second way's outputs the
other way round, times a constant. -/
theorem every_reading_of_opposite_sense_is_the_fold_with_one_ways_outputs_read_the_other_way_round
    (R : Joint → GaussianInt) (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (h2 : ∀ x, R (knockB x) = ⟨0, -1⟩ * R x) (x : Joint) :
    R x = (⟨0, -1⟩ * v0) * fold ⟨x.c, x.d, x.a, x.b⟩ := by
  have hv1 : v1 = ⟨0, 1⟩ * v0 := by
    have e := h1 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  have hv2 : v2 = ⟨0, -1⟩ * v0 := by
    have e := h2 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockB] using e
  have hv3 : v3 = ⟨0, 1⟩ * v2 := by
    have e := h1 ⟨0, 0, 1, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  rw [hR, hv3, hv2, hv1]
  ext <;> simp [fold] <;> ring

/-- 4. Read with both ways' outputs the other way round, the fold takes both knocks to -i: shared, the other hand. -/
theorem with_both_ways_read_the_other_way_round_the_fold_takes_both_knocks_to_minus_i (x : Joint) :
    fold ⟨(knockA x).d, (knockA x).c, (knockA x).b, (knockA x).a⟩ = ⟨0, -1⟩ * fold ⟨x.d, x.c, x.b, x.a⟩ ∧
      fold ⟨(knockB x).d, (knockB x).c, (knockB x).b, (knockB x).a⟩ = ⟨0, -1⟩ * fold ⟨x.d, x.c, x.b, x.a⟩ := by
  constructor <;> (ext <;> simp [fold, knockA, knockB] <;> ring)

/-- 5. Reading each way in its own order, both knocks go to i (row 557's fold_knockA and fold_knockB). -/
theorem read_with_each_way_in_its_own_order_the_fold_takes_both_knocks_to_i (x : Joint) :
    fold (knockA x) = ⟨0, 1⟩ * fold x ∧ fold (knockB x) = ⟨0, 1⟩ * fold x :=
  ⟨fold_knockA x, fold_knockB x⟩

end APFSib.OutputOrder
