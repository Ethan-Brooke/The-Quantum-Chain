/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_cross_ties_the_coupled_turn_is_the_joints_common_quarter_turn_the_only_one_with_every_operation_a_symmetry_of_the_grid_and_a_grid_gain_is_the_modulators_drop
title: Cross ties in the one world: the coupled step's turn of the grid is the joint's common quarter turn, so the quarter turn of either way and the K layer's, and the only one up to its opposite that goes with every operation on either way; it is a symmetry of the grid, rule steps and makings alike; a gain by the second way is the modulators' gain of a side, keeping one modulator and dropping the other; and the two halves stay in step for any number of coupled steps
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 19:11 Pacific time: "Excellent - proceed. Let’s take time along the
 way to identify more cross ties between the worlds that we can use to make it more robust". A direction.
 No ruling. The ties are to results already on file: Thm_APFPaper6_the_joint_of_two_ways_meets_what_the_
 shared_quarter_turn_follows_from, Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5, and pass 215.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld. Nothing is derived from
 the inputs. CORRECTED READING of `Agree` (pass 218 called its left side "the first way's number"): the
 first part of a joint, `J.1`, is the second way's number taken with the first way's part on the first
 heading (`pairOf a b = (cmul a.r a.x b, cmul a.y a.z b)`). The Lean is unchanged.
statement: in words.
 1. The coupled step's turn of a joint is the joint's common quarter turn, `jquarter`.
 2. So it is the quarter turn of either way, as an operation on that way.
 3. Turning either way's number by a quarter turns their joint by it.
 4. It is the K layer's joint quarter turn.
 5. A map of joints that adds, goes with every operation on either way, and twice over is the turn by a
    half, is the coupled turn or its opposite.
 6. The turn commutes with each of the grid's rule steps, and with what every grid fragment does: the grid
    fragment does the same thing after the turn, up to the turn.
 7. In step at a pair of places, a gain by the second way of a side there leaves at the first part of the
    joint the modulators' number on that side: one modulator kept, the other dropped.
 8. In step, a gain by the first way of the first side at the first place keeps the two halves in step;
    a gain of the other side breaks it.
 9. With both rings settled and the two halves in step, any number of coupled steps keep them in step and
    the rings settled.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step
import Theorems.Thm_APFPaper6_the_joint_of_two_ways_meets_what_the_shared_quarter_turn_follows_from
import Theorems.Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1. The coupled step's turn of a joint is the joint's common quarter turn. -/
theorem the_coupled_turn_is_the_joints_common_quarter_turn (J : APFPaper6.TwoWays.Joint2) :
    turnJ J = APFPaper6.TwoWays.jquarter J := by
  simp [turnJ, APFPaper6.TwoWays.jquarter, APFPaper6.TwoWays.quarter, turn_eq]

/-- 2. So it is the quarter turn of either way, as an operation on that way. -/
theorem the_coupled_turn_is_the_quarter_turn_of_either_way (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.actFirst ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ J = turnJ J ∧
      APFPaper6.TwoWays.actSecond ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ J = turnJ J := by
  rw [the_coupled_turn_is_the_joints_common_quarter_turn]
  exact APFPaper6.TwoWays.the_quarter_turn_of_either_way_is_an_operation_and_is_the_quarter_turn_of_the_joint J

/-- 3. Turning either way's number by a quarter turns their joint by it. -/
theorem turning_either_ways_number_turns_their_joint (a b : Num4) :
    APFPaper6.TwoWays.pairOf (APFPaper6.TwoWays.quarter a) b = turnJ (APFPaper6.TwoWays.pairOf a b) ∧
      APFPaper6.TwoWays.pairOf a (APFPaper6.TwoWays.quarter b) = turnJ (APFPaper6.TwoWays.pairOf a b) := by
  rw [the_coupled_turn_is_the_joints_common_quarter_turn]
  exact APFPaper6.TwoWays.the_common_quarter_turn_of_either_way_is_that_of_the_joint a b

/-- 4. It is the K layer's joint quarter turn. -/
theorem the_coupled_turn_is_the_K_layers_joint_quarter_turn (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jointOf (turnJ J) = APFPaper5.K4.jointQuarter (APFPaper6.TwoWays.jointOf J) := by
  rw [the_coupled_turn_is_the_joints_common_quarter_turn]
  exact APFPaper6.TwoWays.the_common_quarter_turn_is_the_K_layers J

/-- 5. Up to its opposite, the coupled turn is the only quarter turn that goes with every operation on
either way. -/
theorem the_coupled_turn_is_the_only_one_with_every_operation_up_to_its_opposite
    (G : APFPaper6.TwoWays.Joint2 → APFPaper6.TwoWays.Joint2)
    (hadd : ∀ J K, G (APFPaper6.TwoWays.jadd J K) = APFPaper6.TwoWays.jadd (G J) (G K))
    (h1 : ∀ (A B : Num4) J, G (APFPaper6.TwoWays.actFirst A B J) = APFPaper6.TwoWays.actFirst A B (G J))
    (h2 : ∀ (A B : Num4) J, G (APFPaper6.TwoWays.actSecond A B J) = APFPaper6.TwoWays.actSecond A B (G J))
    (hsq : ∀ J, G (G J) = APFPaper6.TwoWays.jcmul (-1) 0 J) :
    (∀ J, G J = turnJ J) ∨ (∀ J, G J = APFPaper6.TwoWays.jcmul 0 (-1) J) := by
  rcases APFPaper6.TwoWays.a_quarter_turn_that_goes_with_every_operation_on_either_way_is_the_joints_or_its_opposite
      G hadd h1 h2 hsq with h | h
  · exact Or.inl (fun J => (h J).trans (the_coupled_turn_is_the_joints_common_quarter_turn J).symm)
  · exact Or.inr h

theorem turn_relay (q : Num4) :
    turnInPlace uTurn (APFPaper6.MarkWorld.relay q) = APFPaper6.MarkWorld.relay (turnInPlace uTurn q) := by
  simp only [turn_eq, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem turnJ_swapJ (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWaysGrid.swapJ J) = APFPaper6.TwoWaysGrid.swapJ (turnJ J) := by
  simp [turnJ, APFPaper6.TwoWaysGrid.swapJ, turn_eq]

theorem turn_tickField (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    turnInPlace uTurn (APFPaper6.MarkGrid.tickField k ψ p) =
      APFPaper6.MarkGrid.tickField k (fun p' => turnInPlace uTurn (ψ p')) p := by
  simp only [APFPaper6.MarkGrid.tickField, turn_eq, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

/-- 6a. The turn commutes with each of the grid's rule steps. -/
theorem the_turn_commutes_with_the_grids_rule_steps (k : Fin 3) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnField (APFPaper6.TwoWaysGrid.tickFirst k Ψ) = APFPaper6.TwoWaysGrid.tickFirst k (turnField Ψ) ∧
      turnField (APFPaper6.TwoWaysGrid.tickSecond k Ψ) = APFPaper6.TwoWaysGrid.tickSecond k (turnField Ψ) := by
  constructor
  · funext p q
    simp only [turnField, APFPaper6.TwoWaysGrid.tickFirst]
    rw [turnJ_swapJ]
    congr 1
    simp only [turnJ, turn_tickField]
    congr 1 <;> congr 1 <;> funext p' <;> simp [APFPaper6.TwoWaysGrid.swapJ, turn_eq]
  · funext p q
    simp only [turnField, APFPaper6.TwoWaysGrid.tickSecond, turnJ, turn_tickField]

/-- 6b. Every grid fragment does the same thing after the turn, up to the turn. -/
theorem every_grid_fragment_does_the_same_after_the_turn_up_to_the_turn {c c' : GCtx}
    (f : APFPaper6.TiedGrid.Fr c c') (x : APFPaper6.TiedGrid.St) :
    APFPaper6.TiedGrid.act f (x.1, turnField x.2) =
      ((APFPaper6.TiedGrid.act f x).1, turnField (APFPaper6.TiedGrid.act f x).2) := by
  cases f with
  | rd => rfl
  | rdPair => rfl
  | mk w p s =>
      show (_, APFPaper6.TwoWaysGrid.madeF w p s (turnField x.2)) =
        (_, turnField (APFPaper6.TwoWaysGrid.madeF w p s x.2))
      rw [the_turn_commutes_with_every_making_of_the_grid.1]; rfl
  | mkPair p u =>
      show (_, APFPaper6.TwoWaysGrid.madePairF p u (turnField x.2)) =
        (_, turnField (APFPaper6.TwoWaysGrid.madePairF p u x.2))
      rw [the_turn_commutes_with_every_making_of_the_grid.2]; rfl
  | tick1 =>
      show (_, APFPaper6.TwoWaysGrid.tickFirst _ (turnField x.2)) =
        (_, turnField (APFPaper6.TwoWaysGrid.tickFirst _ x.2))
      rw [(the_turn_commutes_with_the_grids_rule_steps _ _).1]; rfl
  | tick2 =>
      show (_, APFPaper6.TwoWaysGrid.tickSecond _ (turnField x.2)) =
        (_, turnField (APFPaper6.TwoWaysGrid.tickSecond _ x.2))
      rw [(the_turn_commutes_with_the_grids_rule_steps _ _).2]; rfl

/-- 7. In step at a pair of places, a gain by the second way of a side there leaves at the first part of the
joint the modulators' number on that side: one modulator kept, the other dropped. -/
theorem in_step_a_gain_by_the_second_way_is_the_modulators_gain_of_that_side (a : GCtx) (p0 q0 : V3)
    (s : Bool) (x : St (a, APFMark.Inside.twoModulators)) (hA : Agree a p0 q0 x) :
    ((act (Fr.grid APFMark.Inside.twoModulators (APFPaper6.TiedGrid.Fr.mk a false q0 s)) x).1.2 p0 q0).1 =
      APFPaper6.MarkWorld.partOn s
        (APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)) := by
  unfold Agree at hA
  show (APFPaper6.TwoWaysGrid.madeSecondF q0 s x.1.2 p0 q0).1 = _
  simp [APFPaper6.TwoWaysGrid.madeSecondF, APFPaper6.TwoWays.gainSecond, hA]

/-- 7'. With the first side, what is left is the first modulator alone. -/
theorem in_step_a_gain_by_the_second_way_of_the_first_side_keeps_the_first_modulator (a : GCtx)
    (p0 q0 : V3) (x : St (a, APFMark.Inside.twoModulators)) (hA : Agree a p0 q0 x) :
    ((act (Fr.grid APFMark.Inside.twoModulators (APFPaper6.TiedGrid.Fr.mk a false q0 true)) x).1.2 p0 q0).1 =
      APFMark.Inside.numOfOne (APFMark.Inside.firstOf x.2) := by
  rw [in_step_a_gain_by_the_second_way_is_the_modulators_gain_of_that_side a p0 q0 true x hA]
  exact (APFMark.Wired.a_gain_of_a_side_keeps_one_modulator_and_drops_the_other _ _).1

/-- 8. A gain by the first way of the first side at the first place keeps the halves in step; of the
other side, breaks it. -/
theorem in_step_a_gain_by_the_first_way_keeps_the_step_on_the_first_side_and_breaks_it_on_the_other
    (a : GCtx) (p0 q0 : V3) (x : St (a, APFMark.Inside.twoModulators)) (hA : Agree a p0 q0 x) :
    Agree a p0 q0 (act (Fr.grid APFMark.Inside.twoModulators (APFPaper6.TiedGrid.Fr.mk a true p0 true)) x) ∧
      ¬ Agree a p0 q0
        (act (Fr.grid APFMark.Inside.twoModulators (APFPaper6.TiedGrid.Fr.mk a true p0 false)) x) := by
  constructor
  · unfold Agree at hA ⊢
    show (APFPaper6.TwoWaysGrid.madeFirstF p0 true x.1.2 p0 q0).1 = _
    simp [APFPaper6.TwoWaysGrid.madeFirstF, APFPaper6.TwoWays.gainFirst, hA]
    rfl
  · intro h
    unfold Agree at h
    have h' : (APFPaper6.TwoWaysGrid.madeFirstF p0 false x.1.2 p0 q0).1 =
        APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2) := h
    simp only [APFPaper6.TwoWaysGrid.madeFirstF, if_true, APFPaper6.TwoWays.gainFirst] at h'
    have hr := congrArg Num4.r h'
    simp only [APFMark.Inside.numOfTwo] at hr
    exact (APFMark.Wired.a_whole_sign_is_not_nought_and_its_square_is_one _).1 hr.symm

/-- 9. With both rings settled and the halves in step, any number of coupled steps keep them in step and
the rings settled. -/
theorem any_number_of_coupled_steps_keep_the_halves_in_step (a : GCtx) (p0 q0 : V3) (n : Nat) :
    ∀ x : St (a, APFMark.Inside.twoModulators),
      APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.firstOf x.2)) →
      APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.secondOf x.2)) →
      Agree a p0 q0 x →
        Agree a p0 q0 ((act (Fr.knockBoth a))^[n] x) ∧
          APFPaper5.K1.SideAndRing.held
            (APFMark.Inside.readsCell (APFMark.Inside.firstOf ((act (Fr.knockBoth a))^[n] x).2)) ∧
          APFPaper5.K1.SideAndRing.held
            (APFMark.Inside.readsCell (APFMark.Inside.secondOf ((act (Fr.knockBoth a))^[n] x).2)) := by
  induction n with
  | zero => intro x h1 h2 hA; exact ⟨hA, h1, h2⟩
  | succ n ih =>
      intro x h1 h2 hA
      have hp := APFMark.Wired.the_two_parts_after_knocks_of_both_places 1 1 x.2
      have e1 : APFMark.Inside.firstOf (act (Fr.knockBoth a) x).2 =
          APFMark.Inside.knockIn APFMark.Inside.cellIn (APFMark.Inside.firstOf x.2) := hp.1
      have e2 : APFMark.Inside.secondOf (act (Fr.knockBoth a) x).2 =
          APFMark.Inside.knockIn APFMark.Inside.cellIn (APFMark.Inside.secondOf x.2) := hp.2
      have k1 := (APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h1).1
      have k2 := (APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h2).1
      rw [← e1] at k1
      rw [← e2] at k2
      rw [Function.iterate_succ_apply]
      exact ih _ k1 k2 (the_coupled_step_keeps_the_modulators_and_the_grid_in_step a p0 q0 x h1 h2 hA)

end APFOne
