/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 735; research, record 196)
name: APFOne_B29b_in_the_one_world_a_hop_of_either_way_beside_the_marks_runs_as_on_the_tied_grid_and_leaves_the_marks_and_from_the_occupant_at_gTwo_every_first_hop_runs
title: B29b. In the one world, a hop of either way, carried beside any context of the marks, runs exactly as on the
 tied grid and leaves the marks as they were; and from the occupant at gTwo every first hop of either way, on either
 side, runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 13:03 Pacific: "yes", to go on to B29b (TARGET by the builder, B29,
 12:01: step 2, the moves lifted to the one world at gTwo, the marks' component untouched). Used: B29a (rows 1595,
 1596); the one world (APFOne: Fr, step, keptFrag, InClass, liftGrid) and its lifting theorems (a grid word runs and
 bills in the one world exactly as alone); the occupant where the coupled step lives (APFOne.gTwo, occTwo).
status: PROVED for the one world as supplied; research row under record 196. No claim beyond the statement.
statement: (1) A hop of either way, carried into the one world beside any context of the marks, executes exactly as
 on the tied grid and leaves the marks' state as it was. (2) So, from a joint at one pair of places, the carried hop
 executes exactly when what it carries is not nothing; it then leaves the marks as they were, sets that way's one
 record and no other, and leaves the hop's field. (3) The carried hop keeps one record in the one world's ledger,
 that way's record as a record of the grid. (4) A carried run of hops of both ways whose makings all have their
 sides open executes, leaves the marks as they were and the run's joint field on the grid. (5) It is in the one
 world's class when the grid's capacity is at least its length. (6) After the tied grid's own ticks, each run's
 term is nothing or what its carried word leaves on the grid, the marks as they were. (7) The occupant's joint is the
 tied one at one pair of places, both at p0. Each way's hop on either side carries the tied joint to a joint that is
 not nothing. (8) So from the occupant at gTwo, every first hop of either way, on either side, is an executed word
 of the one world: it leaves both modulators' places marked as they were, the pair's record at p0 still drawn, that
 way's one record made, and the hop's field.
note: This is B29b. The families read from occTwo with pKeepTwo (B29c) and the bill (B29d) are not touched; nor is the
 coupled step, nor whether a distinction the occupant carries at the first context is carried at the context after
 a tick. What stays chosen: the dictionary (record 197, A18). Moving the world as a native fragment is not touched.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_B29a_on_the_tied_grid_a_hop_of_either_way_is_its_tick_then_its_making_which_runs_exactly_when_what_it_carries_is_not_nothing_and_each_run_is_nothing_or_what_its_word_leaves
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns

namespace APFOne.TiedHops

/-- 1. A hop of either way, carried into the one world beside any context of the marks, executes exactly as on the
tied grid and leaves the marks' state as it was. -/
theorem a_carried_hop_runs_exactly_as_on_the_tied_grid_and_leaves_the_marks (b : APFOne.MCtx) (w : Bool)
    (c : TiedGrid.Ctx) (p : V3) (s : Bool) (X : APFOne.St (c, b)) (Z : APFOne.St (nextCtx w c, b)) :
    Executes APFOne.step (APFOne.liftGrid b (hopWordT w c p s)) X Z ↔
      Executes TiedGrid.step (hopWordT w c p s) X.1 Z.1 ∧ Z.2 = X.2 :=
  APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone b (hopWordT w c p s) X.2 X.1 Z

/-- 2. From a joint at one pair of places, the carried hop executes exactly when what it carries is not nothing. It
then leaves the marks as they were, sets that way's one record and no other, and leaves the hop's field. -/
theorem in_the_one_world_a_hop_of_either_way_runs_exactly_when_what_it_carries_is_not_nothing (b : APFOne.MCtx)
    (w : Bool) (c : TiedGrid.Ctx) (s : Bool) (o : V3 × V3) (J : TwoWays.Joint2) (X : APFOne.St (c, b))
    (hx : X.1.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) :
    ((∃ Z : APFOne.St (nextCtx w c, b), Executes APFOne.step
        (APFOne.liftGrid b (hopWordT w c (placeOf w (movePair w (axisAfter w c) s o)) s)) X Z) ↔
        carriedBy w s J ≠ TwoWaysGrid.zeroJ) ∧
      ∀ Z : APFOne.St (nextCtx w c, b), Executes APFOne.step
          (APFOne.liftGrid b (hopWordT w c (placeOf w (movePair w (axisAfter w c) s o)) s)) X Z →
        Z.2 = X.2 ∧
          Z.1.1 = Function.update X.1.1
            (TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s) true ∧
          Z.1.2 = TwoWaysGrid.onlyAtJ (movePair w (axisAfter w c) s o).1 (movePair w (axisAfter w c) s o).2
            (carriedBy w s J) := by
  obtain ⟨hiff, hwhat⟩ :=
    a_hop_of_either_way_is_an_executed_word_exactly_when_what_it_carries_is_not_nothing w c s o J X.1 hx
  refine ⟨⟨fun ⟨Z, hZ⟩ => hiff.1 ⟨Z.1, ((a_carried_hop_runs_exactly_as_on_the_tied_grid_and_leaves_the_marks
      b w c _ s X Z).1 hZ).1⟩, fun h => ?_⟩, fun Z hZ => ?_⟩
  · obtain ⟨z, hz⟩ := hiff.2 h
    exact ⟨((z, X.2) : APFOne.St (nextCtx w c, b)),
      (a_carried_hop_runs_exactly_as_on_the_tied_grid_and_leaves_the_marks b w c _ s X (z, X.2)).2 ⟨hz, rfl⟩⟩
  · obtain ⟨hz, hm⟩ := (a_carried_hop_runs_exactly_as_on_the_tied_grid_and_leaves_the_marks b w c _ s X Z).1 hZ
    obtain ⟨h1, -, h3⟩ := hwhat Z.1 hz
    exact ⟨hm, h1, h3⟩

/-- 3. On the tied grid a hop word keeps its making's one record. -/
theorem a_hop_word_keeps_its_makings_one_record (g0 : TiedGrid.Ctx) (w : Bool) (c : TiedGrid.Ctx) (p : V3)
    (s : Bool) :
    keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (hopWordT w c p s) =
      {TiedGrid.wayRec w (nextCtx w c) p s} := by
  show TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) ∪ (TiedGrid.keptFrag g0 _ _
    (TiedGrid.Fr.mk (nextCtx w c) w p s) ∪ ∅) = _
  have ht : TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) = ∅ := a_ways_tick_keeps_no_record w c
  rw [ht, Finset.empty_union, Finset.union_empty]
  rfl

/-- 3. So the carried hop keeps one record in the one world's ledger: that way's record, as a record of the grid. -/
theorem a_carried_hop_keeps_one_record_that_ways_record_as_a_record_of_the_grid (g0 : APFOne.Ctx) (b : APFOne.MCtx)
    (w : Bool) (c : TiedGrid.Ctx) (p : V3) (s : Bool) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g0 (APFOne.liftGrid b (hopWordT w c p s)) =
      {(Sum.inl (TiedGrid.wayRec w (nextCtx w c) p s) : APFOne.Rec g0)} := by
  rw [APFOne.a_carried_grid_word_keeps_what_it_keeps_alone, a_hop_word_keeps_its_makings_one_record,
    Finset.map_singleton]
  rfl

/-- 4. A carried run of hops of both ways whose makings all have their sides open executes in the one world; it
leaves the marks as they were and the run's joint field on the grid. -/
theorem in_the_one_world_a_run_of_hops_of_both_ways_with_every_side_open_runs_and_leaves_the_marks
    (b : APFOne.MCtx) (r : List (Bool × Bool)) (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2)
    (X : APFOne.St (c, b)) (hx : X.1.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) (hall : AllOpenJ J r) :
    ∃ Z : APFOne.St ((jointRunWord c o r).1, b),
      Executes APFOne.step (APFOne.liftGrid b (jointRunWord c o r).2) X Z ∧ Z.2 = X.2 ∧
        Z.1.2 = jointRunField (jointRunOf c r) (TwoWaysGrid.onlyAtJ o.1 o.2 J) := by
  obtain ⟨z, hz, hzf⟩ := a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word r c o J X.1 hx hall
  exact ⟨((z, X.2) : APFOne.St ((jointRunWord c o r).1, b)),
    (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone b (jointRunWord c o r).2 X.2 X.1 (z, X.2)).2
      ⟨hz, rfl⟩, rfl, hzf⟩

/-- 5. It is in the one world's class when the grid's capacity is at least its length. -/
theorem in_the_one_world_a_run_of_hops_of_both_ways_with_every_side_open_is_in_the_class (C : NNReal)
    (b : APFOne.MCtx) (r : List (Bool × Bool)) (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2)
    (X : APFOne.St (c, b)) (hx : X.1.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) (hall : AllOpenJ J r)
    (hC : (r.length : NNReal) ≤ C) :
    APFOne.InClass C (c, b) X ⟨((jointRunWord c o r).1, b), APFOne.liftGrid b (jointRunWord c o r).2⟩ :=
  APFOne.what_can_follow_in_the_grid_can_follow_in_the_one_world C c b X.1 X.2 (jointRunWord c o r)
    (a_run_of_hops_of_both_ways_with_every_side_open_is_in_the_class C r c o J X.1 hx hall hC)

/-- 6. After the tied grid's own ticks, each run's term is nothing or what its carried word leaves on the grid, the
marks as they were. -/
theorem in_the_one_world_each_runs_term_is_nothing_or_what_its_carried_word_leaves (b : APFOne.MCtx)
    (c : TiedGrid.Ctx) (ws : List Bool) (o : V3 × V3) (J : TwoWays.Joint2) (X : APFOne.St (c, b))
    (hx : X.1.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) :
    jointTicks (jointAxesFrom c ws) (TwoWaysGrid.onlyAtJ o.1 o.2 J) =
        ((jointRunsAlong (jointAxesFrom c ws)).map (fun r => jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J))).sum ∧
      ∀ r ∈ jointRunsAlong (jointAxesFrom c ws), ∃ h : List (Bool × Bool), h.map Prod.fst = ws ∧
        r = jointRunOf c h ∧
        (jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J) = noJField ∨
          ∃ Z : APFOne.St ((jointRunWord c o h).1, b),
            Executes APFOne.step (APFOne.liftGrid b (jointRunWord c o h).2) X Z ∧ Z.2 = X.2 ∧
              Z.1.2 = jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J)) := by
  obtain ⟨hsum, hruns⟩ :=
    the_joint_field_after_the_tied_grids_ticks_is_a_sum_over_runs_each_nothing_or_what_its_executed_word_leaves
      c ws o J X.1 hx
  refine ⟨hsum, fun r hr => ?_⟩
  obtain ⟨h, hh, hr', hcase⟩ := hruns r hr
  refine ⟨h, hh, hr', ?_⟩
  rcases hcase with h0 | ⟨z, hz, hzf⟩
  · exact Or.inl h0
  · exact Or.inr ⟨((z, X.2) : APFOne.St ((jointRunWord c o h).1, b)),
      (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone b (jointRunWord c o h).2 X.2 X.1 (z, X.2)).2
        ⟨hz, rfl⟩, rfl, hzf⟩

/-- 7. The occupant's joint is the tied one, held at one pair of places, both at `p0`. -/
theorem the_occupants_joint_is_the_tied_one_at_one_pair_of_places (p0 : V3) :
    (APFOne.occTwo p0).1.2 = TwoWaysGrid.onlyAtJ (p0, p0).1 (p0, p0).2 TwoWays.singlet := rfl

/-- 7. Each way's hop on either side carries the tied joint to a joint that is not nothing. -/
theorem each_ways_hop_on_either_side_carries_the_tied_joint_to_something (w s : Bool) :
    carriedBy w s TwoWays.singlet ≠ TwoWaysGrid.zeroJ := by
  intro h
  have h1 := congrArg (fun K : TwoWays.Joint2 => (K.1.r, K.1.x, K.1.y, K.1.z, K.2.r, K.2.x, K.2.y, K.2.z)) h
  cases w <;> cases s <;>
    simp [carriedBy, carriedFirst, carriedSecond, TwoWays.singlet, TwoWaysGrid.swapJ, MarkWorld.relay,
      MarkWorld.partOn, TwoWaysGrid.zeroJ] at h1

/-- 8. So from the occupant at `gTwo`, every first hop of either way, on either side, is an executed word of the one
world. It leaves both modulators' places marked as they were, the pair's record at `p0` still drawn, that way's one
record made, and the hop's field. -/
theorem from_the_occupant_at_gTwo_every_first_hop_of_either_way_on_either_side_runs_and_leaves_the_marks
    (p0 : V3) (w s : Bool) :
    ∃ Z : APFOne.St (nextCtx w APFOne.gTwo.1, APFOne.gTwo.2),
      Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2
        (hopWordT w APFOne.gTwo.1 (placeOf w (movePair w (axisAfter w APFOne.gTwo.1) s (p0, p0))) s))
        (APFOne.occTwo p0) Z ∧
      Z.2 = (APFOne.occTwo p0).2 ∧
      Z.1.1 (TiedGrid.pairRec (0, 0) p0 false) = true ∧
      Z.1.1 (TiedGrid.wayRec w (nextCtx w APFOne.gTwo.1)
        (placeOf w (movePair w (axisAfter w APFOne.gTwo.1) s (p0, p0))) s) = true ∧
      Z.1.2 = TwoWaysGrid.onlyAtJ (movePair w (axisAfter w APFOne.gTwo.1) s (p0, p0)).1
        (movePair w (axisAfter w APFOne.gTwo.1) s (p0, p0)).2 (carriedBy w s TwoWays.singlet) := by
  obtain ⟨hiff, hwhat⟩ := in_the_one_world_a_hop_of_either_way_runs_exactly_when_what_it_carries_is_not_nothing
    APFOne.gTwo.2 w APFOne.gTwo.1 s (p0, p0) TwoWays.singlet (APFOne.occTwo p0)
    (the_occupants_joint_is_the_tied_one_at_one_pair_of_places p0)
  obtain ⟨Z, hZ⟩ := hiff.2 (each_ways_hop_on_either_side_carries_the_tied_joint_to_something w s)
  obtain ⟨hm, h1, h3⟩ := hwhat Z hZ
  refine ⟨Z, hZ, hm, ?_, ?_, h3⟩
  · rw [h1, Function.update_of_ne (by simp [TiedGrid.pairRec, TiedGrid.wayRec])]
    show decide (TiedGrid.pairRec (0, 0) p0 false = TiedGrid.pairRec (0, 0) p0 false) = true
    exact decide_eq_true rfl
  · rw [h1, Function.update_self]

end APFOne.TiedHops
