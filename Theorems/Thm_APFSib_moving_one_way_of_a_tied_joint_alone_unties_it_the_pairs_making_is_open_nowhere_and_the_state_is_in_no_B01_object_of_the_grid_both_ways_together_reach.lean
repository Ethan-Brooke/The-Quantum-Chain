/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_moving_one_way_of_a_tied_joint_alone_unties_it_the_pairs_making_is_open_nowhere_and_the_state_is_in_no_B01_object_of_the_grid_both_ways_together_reach
title: Moving one way of a tied joint alone unties it: the pair's making is open nowhere, and the state is in no B01
 object of the grid that moving both ways together reaches
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 21:51: "Grid" (the grid work left by packet 34: one way moved alone, and a
 joint held at more than one pair of places). Used: B01's class; Cont; the tied grid (APFPaper6.TiedGrid: step,
 resource, calibration, cap, InClass, tie, a_tie_is_in_the_class_iff); the joint field (APFPaper6.TwoWaysGrid:
 onlyAtJ, openPairAt, pairOpen, gainPair, zeroJ); this packet's thirty-third and thirty-fourth files (movePlace,
 moveStT, moved_place_eq_iff, a_run_of_moves_holds_a_tied_joint_at_one_place) and thirty-fifth definition file
 (moveStOne). Basis line: built against master 76b2c9b, BASIS 58; bears on row 540 on the tied grid and on what
 "in step" asks of a tied pair's places; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. A tied joint: J held with both ways at one place c, the pair's making open on side u there,
 every record unmade.
 1. (moving_the_first_way_then_the_second_is_moving_both) Moving the second way one place and then the first is
    moving both ways together.
 2. (a_move_takes_every_place_elsewhere) A move takes every place to another.
 3. (a_tied_joint_with_the_first_way_moved_alone, a_tied_joint_with_the_second_way_moved_alone) With one way moved
    alone, the joint is held at a pair of places one apart.
 4. (with_one_way_moved_alone_the_pairs_making_is_open_nowhere) There the pair's making is open at no place, on
    either side.
 5. (untied_is_in_no_object_of_the_tied_grid, moving_the_first_way_alone_takes_a_tied_joint_out_of_the_grid,
    moving_the_second_way_alone_takes_a_tied_joint_out_of_the_grid)
    So with one way moved alone the state is in no B01 object that runs of moves, both ways together, reach from
    the tied joint: each of those has the pair's making in its class at the place the run reaches.
 6. (a_step_of_both_ways_passes_through_an_untied_state) So a step of both ways, taken one way at a time, passes
    through a state that is in no B01 object of the grid.
note: What it shows. On the tied grid a tied pair's places move as one: moving one way alone unties the pair, and
 the moved state leaves the grid that packet 34 found. Not by this file: whether moving one way alone keeps one
 profile one (row 540's hwell for such moves); what runs of one way's moves alone reach from an untied start. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneWayOfTheTiedGridMovedAloneARecordAndAStateWithOneWayMovedOnePlaceAndTheOtherWayAndThePairLeft
import Theorems.Thm_APFSib_moving_the_tied_grid_one_place_both_ways_together_keeps_one_profile_one_so_by_row_540_a_tied_joint_held_at_one_place_moved_reaches_the_grid_of_three_axes

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneWayMoved

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.MovedGrid
  APFSib.MobiusOccupant.MovedTiedGrid APFPaper6.MarkGrid

/-- 1. Moving the second way one place and then the first is moving both ways together. -/
theorem moving_the_first_way_then_the_second_is_moving_both (h : Fin 3 × Bool) (Ψ : JField) :
    moveStOne true h (moveStOne false h ((fun _ => false), Ψ)) = moveStT h ((fun _ => false), Ψ) := by
  rfl

/-- 2. A move takes every place to another. -/
theorem a_move_takes_every_place_elsewhere (h : Fin 3 × Bool) (c : V3) : movePlace h c ≠ c := by
  obtain ⟨k, s⟩ := h
  intro e
  rw [V3.ext_iff] at e
  fin_cases k <;> cases s <;> simp [movePlace, ahead, behind] at e

/-- 3. A tied joint with the first way moved alone: held at a pair of places one apart. -/
theorem a_tied_joint_with_the_first_way_moved_alone (h : Fin 3 × Bool) (c : V3) (J : APFPaper6.TwoWays.Joint2) :
    moveStOne true h ((fun _ => false), onlyAtJ c c J) = ((fun _ => false), onlyAtJ (movePlace h c) c J) := by
  refine Prod.ext rfl (funext fun a => funext fun b => ?_)
  show onlyAtJ c c J (movePlace (h.1, !h.2) a) b = onlyAtJ (movePlace h c) c J a b
  have ea := moved_place_eq_iff (h.1, !h.2) c a
  simp only [Bool.not_not, Prod.mk.eta] at ea
  simp only [onlyAtJ]
  by_cases hab : a = movePlace h c ∧ b = c
  · rw [if_pos hab, if_pos ⟨ea.2 hab.1, hab.2⟩]
  · rw [if_neg hab, if_neg]
    rintro ⟨h1, h2⟩
    exact hab ⟨ea.1 h1, h2⟩

/-- 3. A tied joint with the second way moved alone: held at a pair of places one apart. -/
theorem a_tied_joint_with_the_second_way_moved_alone (h : Fin 3 × Bool) (c : V3) (J : APFPaper6.TwoWays.Joint2) :
    moveStOne false h ((fun _ => false), onlyAtJ c c J) = ((fun _ => false), onlyAtJ c (movePlace h c) J) := by
  refine Prod.ext rfl (funext fun a => funext fun b => ?_)
  show onlyAtJ c c J a (movePlace (h.1, !h.2) b) = onlyAtJ c (movePlace h c) J a b
  have eb := moved_place_eq_iff (h.1, !h.2) c b
  simp only [Bool.not_not, Prod.mk.eta] at eb
  simp only [onlyAtJ]
  by_cases hab : a = c ∧ b = movePlace h c
  · rw [if_pos hab, if_pos ⟨hab.1, eb.2 hab.2⟩]
  · rw [if_neg hab, if_neg]
    rintro ⟨h1, h2⟩
    exact hab ⟨h1, eb.1 h2⟩

/-- 4. With the two ways at different places, the pair's making is open at no place, on either side. -/
theorem with_one_way_moved_alone_the_pairs_making_is_open_nowhere (c d : V3) (hcd : c ≠ d)
    (J : APFPaper6.TwoWays.Joint2) (p : V3) (u : Bool) : ¬ openPairAt p u (onlyAtJ c d J) := by
  intro ho
  have hnot : ¬ (p = c ∧ p = d) := fun h => hcd (h.1.symm.trans h.2)
  change pairOpen u (onlyAtJ c d J p p) at ho
  simp only [onlyAtJ, if_neg hnot] at ho
  apply ho
  cases u <;> rfl

/-- 5. A state with the pair's making open nowhere is in no B01 object that runs of moves, both ways together,
reach from a tied joint. -/
theorem untied_is_in_no_object_of_the_tied_grid (C : NNReal) (hC : 1 ≤ C) (g : APFPaper6.TiedGrid.Ctx) (c : V3)
    (J : APFPaper6.TwoWays.Joint2) (u : Bool) (hJ : pairOpen u J) (y : APFPaper6.TiedGrid.St)
    (hy : ∀ p, ¬ openPairAt p u y.2) (w : List (Fin 3 × Bool)) :
    APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) y ≠
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) := by
  intro e
  have hr := (Equivalence.eqvGen_iff
    (r := fun a b : APFPaper6.TiedGrid.St =>
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g a =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact e)
  have hw := congrFun hr (APFPaper6.TiedGrid.tie g (w.foldr movePlace c) u)
  have yes : APFPaper6.TiedGrid.InClass C g (w.foldr moveStT ((fun _ => false), onlyAtJ c c J))
      (APFPaper6.TiedGrid.tie g (w.foldr movePlace c) u) := by
    rw [a_run_of_moves_holds_a_tied_joint_at_one_place, APFPaper6.TiedGrid.a_tie_is_in_the_class_iff]
    refine ⟨?_, hC⟩
    show pairOpen u (onlyAtJ (w.foldr movePlace c) (w.foldr movePlace c) J (w.foldr movePlace c) (w.foldr movePlace c))
    simp only [onlyAtJ, and_self, if_true]
    exact hJ
  have yes' : APFPaper6.TiedGrid.InClass C g y (APFPaper6.TiedGrid.tie g (w.foldr movePlace c) u) := by
    show Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
      (APFPaper6.TiedGrid.cap C) g _ _
    rw [hw]
    exact yes
  rw [APFPaper6.TiedGrid.a_tie_is_in_the_class_iff] at yes'
  exact hy _ yes'.1

/-- 5. **Moving the first way alone takes a tied joint out of the grid.** -/
theorem moving_the_first_way_alone_takes_a_tied_joint_out_of_the_grid (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (h : Fin 3 × Bool) (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool)
    (hJ : pairOpen u J) (w : List (Fin 3 × Bool)) :
    APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (moveStOne true h ((fun _ => false), onlyAtJ c c J)) ≠
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) := by
  apply untied_is_in_no_object_of_the_tied_grid C hC g c J u hJ _ _ w
  intro p
  rw [a_tied_joint_with_the_first_way_moved_alone]
  exact with_one_way_moved_alone_the_pairs_making_is_open_nowhere _ _ (a_move_takes_every_place_elsewhere h c) J p u

/-- 5. **Moving the second way alone takes a tied joint out of the grid.** -/
theorem moving_the_second_way_alone_takes_a_tied_joint_out_of_the_grid (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (h : Fin 3 × Bool) (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool)
    (hJ : pairOpen u J) (w : List (Fin 3 × Bool)) :
    APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (moveStOne false h ((fun _ => false), onlyAtJ c c J)) ≠
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) := by
  apply untied_is_in_no_object_of_the_tied_grid C hC g c J u hJ _ _ w
  intro p
  rw [a_tied_joint_with_the_second_way_moved_alone]
  exact with_one_way_moved_alone_the_pairs_making_is_open_nowhere _ _
    (Ne.symm (a_move_takes_every_place_elsewhere h c)) J p u

/-- 6. A step of both ways, taken one way at a time, passes through a state in no B01 object of the grid: the
second way moved alone, then the first. -/
theorem a_step_of_both_ways_passes_through_an_untied_state (C : NNReal) (hC : 1 ≤ C) (g : APFPaper6.TiedGrid.Ctx)
    (h : Fin 3 × Bool) (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool) (hJ : pairOpen u J) :
    moveStOne true h (moveStOne false h ((fun _ => false), onlyAtJ c c J)) = moveStT h ((fun _ => false), onlyAtJ c c J) ∧
      ∀ w : List (Fin 3 × Bool),
        APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
            (APFPaper6.TiedGrid.cap C) g) (moveStOne false h ((fun _ => false), onlyAtJ c c J)) ≠
          APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
            (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) :=
  ⟨moving_the_first_way_then_the_second_is_moving_both h _,
    moving_the_second_way_alone_takes_a_tied_joint_out_of_the_grid C hC g h c J u hJ⟩

end APFSib.MobiusOccupant.OneWayMoved
