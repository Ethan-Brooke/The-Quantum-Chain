/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 734; research, record 196)
name: APFOne_B29a_on_the_tied_grid_a_hop_of_either_way_is_its_tick_then_its_making_which_runs_exactly_when_what_it_carries_is_not_nothing_and_each_run_is_nothing_or_what_its_word_leaves
title: B29a. On the tied grid, a hop of either way is an executed word, its tick then its making; the making runs
 exactly when what the hop carries is not nothing; and each run's term is nothing or what its word leaves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:50 Pacific: "yes", to start B29a (TARGET by the builder, B29, 12:01:
 step 1, the moves on the tied grid, two ways). Used: the tied grid (APFPaper6.TiedGrid: runs, act, step, kf,
 InClass); the joint field (APFPaper6.TwoWaysGrid); packet 29 (rows 1546, 1547: the hops of either way, the sum over
 runs of both ways, a hop carries a joint at one pair of places to one pair); Sib's exit (ii) packet (row 1585, the
 hop's place).
status: PROVED for the tied grid as supplied; research row under record 196. No claim beyond the statement.
statement: (1) After its tick, a way's gain of a side reads exactly that way's hop branch, at every pair of places.
 (2) A side is open for a way exactly when its gain is not the joint of nothing. (3) The tied grid's tick of a way is
 that way's tick of the joint field, and its making by a way after the tick leaves the hop branch at the place made.
 (4) A hop of a way carries a joint held at one pair of places to one pair: that way's place moves, the other's
 stays. (5) From a joint at one pair of places, a way's making after its tick, at the place its hop reaches, runs
 exactly when what the hop carries is not nothing. (6) So a hop of either way is an executed word, its tick then its
 making, exactly when what it carries is not nothing; it then keeps one record, that way's record of the side at the
 place reached on its axis after the tick, and leaves the hop's field. (7) A run of hops of both ways whose makings
 all have their sides open is an executed word, and leaves the run's joint field, one joint at the pair of places
 the run reaches. (8) Such a word keeps at most one record per hop, so it is in the class when the capacity is at
 least its length. (9) Every run's term is nothing or what its executed word leaves. (10) The joint field after the
 tied grid's own ticks, from a joint at one pair of places, is the sum over the runs of hops along them; each run is
 a run of ways and sides from that context whose ways are the ticks' ways, and its term is nothing or what its own
 executed word leaves.
note: This is B29a, the moves on the tied grid, two ways. The occupant's alignment at gTwo, the marks' component
 (B29b), the families read from occTwo with pKeepTwo (B29c) and the bill (B29d) are not touched. What stays chosen:
 the dictionary (record 197, A18). Moving the world as a native fragment is not touched. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ATicksWayAndItsMakingAsAHopOfTheTiedGridARunOfHopsOfBothWaysAsAWordEachMakingWhereItsWayIsAndThatEveryMakingAlongItHasItsSideOpen
import Theorems.Thm_APFSib_the_joint_field_after_ticks_of_both_ways_is_the_sum_over_runs_of_both_ways_each_carries_a_joint_to_a_pair_of_places_each_moved_by_its_own_hops

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TiedGrid
open APFSib.MobiusOccupant.JointRuns

namespace APFOne.TiedHops

/-- 1. After its tick, a way's gain of a side reads exactly that way's hop branch, at every pair of places. -/
theorem a_ways_gain_after_its_tick_is_its_hop_branch (k : Fin 3) (s : Bool) (Ψ : TwoWaysGrid.JField) (p q : V3) :
    TwoWays.gainFirst s (TwoWaysGrid.tickFirst k Ψ p q) = hopFirst k s Ψ p q ∧
      TwoWays.gainSecond s (TwoWaysGrid.tickSecond k Ψ p q) = hopSecond k s Ψ p q := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem a_side_is_open_exactly_when_its_part_is_not_nought (s : Bool) (q : Num4) :
    MarkWorld.SideOpen s q ↔ MarkWorld.partOn s q ≠ ⟨0, 0, 0, 0⟩ := by
  cases s
  · simp only [MarkWorld.SideOpen, MarkWorld.partOn, ne_eq, Num4.mk.injEq, true_and]
    tauto
  · simp only [MarkWorld.SideOpen, MarkWorld.partOn, ne_eq, Num4.mk.injEq, and_true]
    tauto

/-- 2. A side is open for a way exactly when its gain is not the joint of nothing. -/
theorem a_side_is_open_for_a_way_exactly_when_its_gain_is_not_nothing (s : Bool) (J : TwoWays.Joint2) :
    (TwoWays.firstOpen s J ↔ TwoWays.gainFirst s J ≠ TwoWaysGrid.zeroJ) ∧
      (TwoWays.secondOpen s J ↔ TwoWays.gainSecond s J ≠ TwoWaysGrid.zeroJ) := by
  constructor
  · cases s
    · simp only [TwoWays.firstOpen, TwoWays.gainFirst, TwoWaysGrid.zeroJ, ne_eq, Prod.mk.injEq, true_and]
    · simp only [TwoWays.firstOpen, TwoWays.gainFirst, TwoWaysGrid.zeroJ, ne_eq, Prod.mk.injEq, and_true]
  · simp only [TwoWays.secondOpen, TwoWays.gainSecond, TwoWaysGrid.zeroJ, ne_eq, Prod.mk.injEq,
      a_side_is_open_exactly_when_its_part_is_not_nought]
    tauto

/-- 3. The tied grid's tick of a way is that way's tick of the joint field, onto its axis after the tick. -/
theorem the_tied_grids_tick_of_a_way_is_its_tick_of_the_joint_field (w : Bool) (c : TiedGrid.Ctx) (x : TiedGrid.St) :
    TiedGrid.runs (tickOf w c) x ∧ TiedGrid.act (tickOf w c) x = (x.1, tickJ (w, axisAfter w c) x.2) := by
  cases w <;> exact ⟨trivial, rfl⟩

/-- 3. A way's making after its tick leaves, at the place made, that way's hop branch, and nothing elsewhere. -/
theorem a_ways_making_after_its_tick_leaves_the_hop_branch_at_the_place_made (k : Fin 3) (s : Bool)
    (Ψ : TwoWaysGrid.JField) (p : V3) :
    TwoWaysGrid.madeFirstF p s (TwoWaysGrid.tickFirst k Ψ) =
        (fun p' q => if p' = p then hopFirst k s Ψ p q else TwoWaysGrid.zeroJ) ∧
      TwoWaysGrid.madeSecondF p s (TwoWaysGrid.tickSecond k Ψ) =
        (fun p' q => if q = p then hopSecond k s Ψ p' p else TwoWaysGrid.zeroJ) := by
  constructor
  · funext p' q
    simp only [TwoWaysGrid.madeFirstF, (a_ways_gain_after_its_tick_is_its_hop_branch k s Ψ p q).1]
  · funext p' q
    simp only [TwoWaysGrid.madeSecondF, (a_ways_gain_after_its_tick_is_its_hop_branch k s Ψ p' p).2]

/-- 4. A hop of a way carries a joint held at one pair of places to one pair: that way's place moves, the other's
stays. -/
theorem a_hop_of_a_way_carries_a_joint_at_one_pair_of_places (w : Bool) (k : Fin 3) (s : Bool) (o : V3 × V3)
    (J : TwoWays.Joint2) :
    hopJ (w, k, s) (TwoWaysGrid.onlyAtJ o.1 o.2 J) =
      TwoWaysGrid.onlyAtJ (movePair w k s o).1 (movePair w k s o).2 (carriedBy w s J) := by
  cases w
  · exact a_second_way_hop_carries_a_joint_at_one_pair_of_places k s o.1 o.2 J
  · exact a_first_way_hop_carries_a_joint_at_one_pair_of_places k s o.1 o.2 J

theorem a_joint_at_one_pair_is_not_nothing_somewhere_exactly_when_it_is_not_nothing (p0 q0 : V3)
    (K : TwoWays.Joint2) :
    ((∃ q : V3, TwoWaysGrid.onlyAtJ p0 q0 K p0 q ≠ TwoWaysGrid.zeroJ) ↔ K ≠ TwoWaysGrid.zeroJ) ∧
      ((∃ p : V3, TwoWaysGrid.onlyAtJ p0 q0 K p q0 ≠ TwoWaysGrid.zeroJ) ↔ K ≠ TwoWaysGrid.zeroJ) := by
  constructor
  · constructor
    · rintro ⟨q, hq⟩ hK
      apply hq
      simp only [TwoWaysGrid.onlyAtJ, true_and, hK, ite_self]
    · intro hK
      exact ⟨q0, by simpa [TwoWaysGrid.onlyAtJ] using hK⟩
  · constructor
    · rintro ⟨p, hp⟩ hK
      apply hp
      simp only [TwoWaysGrid.onlyAtJ, and_true, hK, ite_self]
    · intro hK
      exact ⟨p0, by simpa [TwoWaysGrid.onlyAtJ] using hK⟩

theorem the_place_a_ways_hop_reaches (w : Bool) (k : Fin 3) (s : Bool) (o : V3 × V3) :
    placeOf w (movePair w k s o) = (if w then (movePair w k s o).1 else (movePair w k s o).2) ∧
      (if w then (movePair w k s o).2 else (movePair w k s o).1) = (if w then o.2 else o.1) := by
  cases w <;> exact ⟨rfl, rfl⟩

/-- 5. From a joint at one pair of places, a way's making after its tick, at the place its hop reaches, runs exactly
when what the hop carries is not nothing; and it leaves the hop's field, keeping that way's record. -/
theorem a_ways_making_after_its_tick_runs_exactly_when_what_its_hop_carries_is_not_nothing (w : Bool) (c : TiedGrid.Ctx)
    (s : Bool) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St) (hx : x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) :
    (TiedGrid.runs (TiedGrid.Fr.mk (nextCtx w c) w (placeOf w (movePair w (axisAfter w c) s o)) s)
        (TiedGrid.act (tickOf w c) x) ↔ carriedBy w s J ≠ TwoWaysGrid.zeroJ) ∧
      TiedGrid.act (TiedGrid.Fr.mk (nextCtx w c) w (placeOf w (movePair w (axisAfter w c) s o)) s)
          (TiedGrid.act (tickOf w c) x) =
        (Function.update x.1 (TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s) true,
          TwoWaysGrid.onlyAtJ (movePair w (axisAfter w c) s o).1 (movePair w (axisAfter w c) s o).2
            (carriedBy w s J)) := by
  have hh := a_hop_of_a_way_carries_a_joint_at_one_pair_of_places w (axisAfter w c) s o J
  cases w
  · -- the second way
    have e : (TiedGrid.act (tickOf false c) x).2 = TwoWaysGrid.tickSecond (c.2 + 1) x.2 := rfl
    have hh' : hopSecond (c.2 + 1) s x.2 = TwoWaysGrid.onlyAtJ o.1 (APFSib.ExitTwo.hopPlace (c.2 + 1) s o.2)
        (carriedSecond s J) := by rw [hx]; exact hh
    constructor
    · show TwoWaysGrid.openSecondAt (APFSib.ExitTwo.hopPlace (c.2 + 1) s o.2) s
        (TiedGrid.act (tickOf false c) x).2 ↔ _
      rw [e]
      simp only [TwoWaysGrid.openSecondAt, (a_side_is_open_for_a_way_exactly_when_its_gain_is_not_nothing _ _).2,
        (a_ways_gain_after_its_tick_is_its_hop_branch _ _ _ _ _).2, hh']
      exact (a_joint_at_one_pair_is_not_nothing_somewhere_exactly_when_it_is_not_nothing _ _ _).2
    · show (Function.update x.1 _ true, TwoWaysGrid.madeSecondF _ s (TiedGrid.act (tickOf false c) x).2) = _
      rw [e, (a_ways_making_after_its_tick_leaves_the_hop_branch_at_the_place_made _ _ _ _).2]
      congr 1
      funext p' q
      simp only [placeOf, movePair, axisAfter, carriedBy]
      rw [hh']
      by_cases hq : q = APFSib.ExitTwo.hopPlace (c.2 + 1) s o.2
      · subst hq; simp
      · simp [TwoWaysGrid.onlyAtJ, hq]
  · -- the first way
    have e : (TiedGrid.act (tickOf true c) x).2 = TwoWaysGrid.tickFirst (c.1 + 1) x.2 := rfl
    have hh' : hopFirst (c.1 + 1) s x.2 = TwoWaysGrid.onlyAtJ (APFSib.ExitTwo.hopPlace (c.1 + 1) s o.1) o.2
        (carriedFirst s J) := by rw [hx]; exact hh
    constructor
    · show TwoWaysGrid.openFirstAt (APFSib.ExitTwo.hopPlace (c.1 + 1) s o.1) s
        (TiedGrid.act (tickOf true c) x).2 ↔ _
      rw [e]
      simp only [TwoWaysGrid.openFirstAt, (a_side_is_open_for_a_way_exactly_when_its_gain_is_not_nothing _ _).1,
        (a_ways_gain_after_its_tick_is_its_hop_branch _ _ _ _ _).1, hh']
      exact (a_joint_at_one_pair_is_not_nothing_somewhere_exactly_when_it_is_not_nothing _ _ _).1
    · show (Function.update x.1 _ true, TwoWaysGrid.madeFirstF _ s (TiedGrid.act (tickOf true c) x).2) = _
      rw [e, (a_ways_making_after_its_tick_leaves_the_hop_branch_at_the_place_made _ _ _ _).1]
      congr 1
      funext p' q
      simp only [placeOf, movePair, axisAfter, carriedBy]
      rw [hh']
      by_cases hp : p' = APFSib.ExitTwo.hopPlace (c.1 + 1) s o.1
      · subst hp; simp
      · simp [TwoWaysGrid.onlyAtJ, hp]

theorem a_hop_word_executes_exactly_when_its_making_runs_after_the_tick (w : Bool) (c : TiedGrid.Ctx) (p : V3) (s : Bool)
    (x y : TiedGrid.St) :
    Executes TiedGrid.step (hopWordT w c p s) x y ↔
      TiedGrid.runs (TiedGrid.Fr.mk (nextCtx w c) w p s) (TiedGrid.act (tickOf w c) x) ∧
        y = TiedGrid.act (TiedGrid.Fr.mk (nextCtx w c) w p s) (TiedGrid.act (tickOf w c) x) := by
  constructor
  · rintro ⟨y1, ⟨-, rfl⟩, y2, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨(the_tied_grids_tick_of_a_way_is_its_tick_of_the_joint_field w c x).1, rfl⟩, _, ⟨h, rfl⟩, rfl⟩

/-- 6. So a hop of either way is an executed word, its tick then its making, exactly when what it carries is not
nothing. It then keeps that way's record of the side at the place reached, on its axis after the tick, and leaves
the hop's field. -/
theorem a_hop_of_either_way_is_an_executed_word_exactly_when_what_it_carries_is_not_nothing (w : Bool) (c : TiedGrid.Ctx)
    (s : Bool) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St) (hx : x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) :
    ((∃ y : TiedGrid.St, Executes TiedGrid.step (hopWordT w c (placeOf w (movePair w (axisAfter w c) s o)) s) x y) ↔
        carriedBy w s J ≠ TwoWaysGrid.zeroJ) ∧
      ∀ y : TiedGrid.St, Executes TiedGrid.step (hopWordT w c (placeOf w (movePair w (axisAfter w c) s o)) s) x y →
        y.1 = Function.update x.1 (TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s) true ∧
          y.2 = hopJ (w, axisAfter w c, s) x.2 ∧
          y.2 = TwoWaysGrid.onlyAtJ (movePair w (axisAfter w c) s o).1 (movePair w (axisAfter w c) s o).2
            (carriedBy w s J) := by
  obtain ⟨hrun, hact⟩ := a_ways_making_after_its_tick_runs_exactly_when_what_its_hop_carries_is_not_nothing
    w c s o J x hx
  refine ⟨⟨fun ⟨y, hy⟩ => hrun.1 ((a_hop_word_executes_exactly_when_its_making_runs_after_the_tick _ _ _ _ x y).1 hy).1,
    fun h => ⟨_, (a_hop_word_executes_exactly_when_its_making_runs_after_the_tick _ _ _ _ x _).2 ⟨hrun.2 h, rfl⟩⟩⟩,
    fun y hy => ?_⟩
  obtain ⟨-, rfl⟩ := (a_hop_word_executes_exactly_when_its_making_runs_after_the_tick _ _ _ _ x y).1 hy
  rw [hact]
  refine ⟨rfl, ?_, rfl⟩
  rw [hx, a_hop_of_a_way_carries_a_joint_at_one_pair_of_places]

/-- 7. A run of hops of both ways whose makings all have their sides open is an executed word of the tied grid, and
leaves the run's joint field. -/
theorem a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word (r : List (Bool × Bool)) :
    ∀ (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St), x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J →
      AllOpenJ J r →
      ∃ y : TiedGrid.St, Executes TiedGrid.step (jointRunWord c o r).2 x y ∧
        y.2 = jointRunField (jointRunOf c r) (TwoWaysGrid.onlyAtJ o.1 o.2 J) := by
  induction r with
  | nil =>
    intro c o J x hx _
    exact ⟨x, rfl, hx⟩
  | cons h r ih =>
    intro c o J x hx hall
    obtain ⟨w, s⟩ := h
    obtain ⟨hs, hrest⟩ := hall
    obtain ⟨⟨-, hex⟩, hwhat⟩ :=
      a_hop_of_either_way_is_an_executed_word_exactly_when_what_it_carries_is_not_nothing w c s o J x hx
    obtain ⟨y2, hy2⟩ := hex hs
    obtain ⟨-, -, hy2f⟩ := hwhat y2 hy2
    obtain ⟨z, hz, hzf⟩ := ih (nextCtx w c) (movePair w (axisAfter w c) s o) _ y2 hy2f hrest
    obtain ⟨y1, hy1, y2', hy2', hnil⟩ := hy2
    have hnil' : y2' = y2 := hnil
    subst hnil'
    refine ⟨z, Exists.intro y1 (And.intro hy1 (Exists.intro y2' (And.intro hy2' hz))), ?_⟩
    rw [hzf]
    show _ = jointRunField (jointRunOf (nextCtx w c) r) (hopJ (w, axisAfter w c, s) (TwoWaysGrid.onlyAtJ o.1 o.2 J))
    rw [a_hop_of_a_way_carries_a_joint_at_one_pair_of_places]

/-- 7. The joint field such a word leaves is one joint at the pair of places the run reaches. -/
theorem a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    (r : List (Bool × Bool)) (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St)
    (hx : x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) (hall : AllOpenJ J r) :
    ∃ y : TiedGrid.St, Executes TiedGrid.step (jointRunWord c o r).2 x y ∧
      y.2 = TwoWaysGrid.onlyAtJ (jointReach (jointRunOf c r) o).1 (jointReach (jointRunOf c r) o).2
        (jointCarried (jointRunOf c r) J) := by
  obtain ⟨y, hy, hyf⟩ := a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word r c o J x hx hall
  exact ⟨y, hy, hyf.trans (a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches _ _ _ _)⟩

theorem a_ways_tick_keeps_no_record (w : Bool) (c : TiedGrid.Ctx) : TiedGrid.kf (tickOf w c) = ∅ := by
  cases w <;> rfl

/-- 8. A run's word keeps at most one record per hop. -/
theorem a_joint_runs_word_keeps_at_most_one_record_per_hop (g0 : TiedGrid.Ctx) (r : List (Bool × Bool)) :
    ∀ (c : TiedGrid.Ctx) (o : V3 × V3),
      (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (jointRunWord c o r).2).card ≤ r.length := by
  induction r with
  | nil =>
    intro c o
    show (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (Word.nil c : Word TiedGrid.Fr c c)).card ≤ 0
    simp [keptByFragments]
  | cons h r ih =>
    intro c o
    obtain ⟨w, s⟩ := h
    show (TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) ∪ (TiedGrid.keptFrag g0 (nextCtx w c) (nextCtx w c)
      (TiedGrid.Fr.mk (nextCtx w c) w (placeOf w (movePair w (axisAfter w c) s o)) s) ∪
        keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0
          (jointRunWord (nextCtx w c) (movePair w (axisAfter w c) s o) r).2)).card ≤ ((w, s) :: r).length
    have hr := ih (nextCtx w c) (movePair w (axisAfter w c) s o)
    have ht : TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) = ∅ := a_ways_tick_keeps_no_record w c
    rw [ht, Finset.empty_union]
    simp only [TiedGrid.keptFrag, TiedGrid.kf, List.length_cons]
    calc _ ≤ ({TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s} : Finset TiedGrid.Rc).card + _ :=
          Finset.card_union_le _ _
      _ ≤ 1 + r.length := by simp only [Finset.card_singleton]; omega
      _ = r.length + 1 := by omega

/-- 8. So such a word is in the class when the capacity is at least its length. -/
theorem a_run_of_hops_of_both_ways_with_every_side_open_is_in_the_class (C : NNReal) (r : List (Bool × Bool))
    (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St) (hx : x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J)
    (hall : AllOpenJ J r) (hC : (r.length : NNReal) ≤ C) :
    TiedGrid.InClass C c x (jointRunWord c o r) := by
  obtain ⟨y, hy, -⟩ := a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word r c o J x hx hall
  refine ⟨⟨y, hy⟩, ?_⟩
  show ((keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c (jointRunWord c o r).2).card : NNReal) ≤ C
  exact le_trans (Nat.cast_le.mpr (a_joint_runs_word_keeps_at_most_one_record_per_hop c r c o)) hC

theorem the_joint_of_nothing_at_one_pair_is_the_field_of_nothing (p q : V3) :
    TwoWaysGrid.onlyAtJ p q TwoWaysGrid.zeroJ = noJField := by
  funext p' q'
  simp only [TwoWaysGrid.onlyAtJ, noJField, ite_self]

theorem a_hop_carries_nothing_to_nothing (w s : Bool) : carriedBy w s TwoWaysGrid.zeroJ = TwoWaysGrid.zeroJ := by
  cases w <;> cases s <;> rfl

theorem a_joint_run_keeps_the_field_of_nothing (r : List (Bool × Fin 3 × Bool)) :
    jointRunField r noJField = noJField := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨w, k, s⟩ := h
    show jointRunField r (hopJ (w, k, s) noJField) = noJField
    have e : hopJ (w, k, s) noJField = noJField := by
      rw [← the_joint_of_nothing_at_one_pair_is_the_field_of_nothing (⟨0, 0, 0⟩ : V3) ⟨0, 0, 0⟩]
      rw [a_hop_of_a_way_carries_a_joint_at_one_pair_of_places w k s (⟨0, 0, 0⟩, ⟨0, 0, 0⟩),
        a_hop_carries_nothing_to_nothing, the_joint_of_nothing_at_one_pair_is_the_field_of_nothing]
      exact (the_joint_of_nothing_at_one_pair_is_the_field_of_nothing _ _).symm
    rw [e, ih]

/-- 9. Every run's term is nothing or what its executed word leaves. -/
theorem every_joint_runs_term_is_nothing_or_what_its_executed_word_leaves (r : List (Bool × Bool)) :
    ∀ (c : TiedGrid.Ctx) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St), x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J →
      jointRunField (jointRunOf c r) (TwoWaysGrid.onlyAtJ o.1 o.2 J) = noJField ∨
        ∃ y : TiedGrid.St, Executes TiedGrid.step (jointRunWord c o r).2 x y ∧
          y.2 = jointRunField (jointRunOf c r) (TwoWaysGrid.onlyAtJ o.1 o.2 J) := by
  intro c o J x hx
  by_cases hall : AllOpenJ J r
  · exact Or.inr (a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word r c o J x hx hall)
  · left
    clear hx x
    induction r generalizing c o J with
    | nil => exact absurd trivial hall
    | cons h r ih =>
      obtain ⟨w, s⟩ := h
      show jointRunField (jointRunOf (nextCtx w c) r) (hopJ (w, axisAfter w c, s) (TwoWaysGrid.onlyAtJ o.1 o.2 J)) =
        noJField
      rw [a_hop_of_a_way_carries_a_joint_at_one_pair_of_places]
      by_cases hs : carriedBy w s J = TwoWaysGrid.zeroJ
      · rw [hs, the_joint_of_nothing_at_one_pair_is_the_field_of_nothing, a_joint_run_keeps_the_field_of_nothing]
      · exact ih (nextCtx w c) _ _ (fun hr => hall ⟨hs, hr⟩)

theorem the_runs_along_the_tied_grids_ticks_are_runs_of_ways_and_sides (ws : List Bool) :
    ∀ (c : TiedGrid.Ctx), ∀ r ∈ jointRunsAlong (jointAxesFrom c ws),
      ∃ h : List (Bool × Bool), h.map Prod.fst = ws ∧ r = jointRunOf c h := by
  induction ws with
  | nil =>
    intro c r hr
    simp only [jointAxesFrom, jointRunsAlong, List.mem_singleton] at hr
    exact ⟨[], rfl, by simp [hr, jointRunOf]⟩
  | cons w ws ih =>
    intro c r hr
    simp only [jointAxesFrom, jointRunsAlong, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · obtain ⟨h, hh, rfl⟩ := ih (nextCtx w c) r' hr'
      exact ⟨(w, true) :: h, by simp [hh], rfl⟩
    · obtain ⟨h, hh, rfl⟩ := ih (nextCtx w c) r' hr'
      exact ⟨(w, false) :: h, by simp [hh], rfl⟩

/-- 10. The joint field after the tied grid's own ticks, from a joint at one pair of places, is the sum over the runs
of hops along them; each run is a run of ways and sides from that context whose ways are the ticks' ways, and its
term is nothing or what its own executed word leaves. -/
theorem the_joint_field_after_the_tied_grids_ticks_is_a_sum_over_runs_each_nothing_or_what_its_executed_word_leaves
    (c : TiedGrid.Ctx) (ws : List Bool) (o : V3 × V3) (J : TwoWays.Joint2) (x : TiedGrid.St)
    (hx : x.2 = TwoWaysGrid.onlyAtJ o.1 o.2 J) :
    jointTicks (jointAxesFrom c ws) (TwoWaysGrid.onlyAtJ o.1 o.2 J) =
        ((jointRunsAlong (jointAxesFrom c ws)).map (fun r => jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J))).sum ∧
      ∀ r ∈ jointRunsAlong (jointAxesFrom c ws), ∃ h : List (Bool × Bool), h.map Prod.fst = ws ∧
        r = jointRunOf c h ∧
        (jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J) = noJField ∨
          ∃ y : TiedGrid.St, Executes TiedGrid.step (jointRunWord c o h).2 x y ∧
            y.2 = jointRunField r (TwoWaysGrid.onlyAtJ o.1 o.2 J)) := by
  refine ⟨the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways _ _, fun r hr => ?_⟩
  obtain ⟨h, hh, rfl⟩ := the_runs_along_the_tied_grids_ticks_are_runs_of_ways_and_sides ws c r hr
  exact ⟨h, hh, rfl, every_joint_runs_term_is_nothing_or_what_its_executed_word_leaves h c o J x hx⟩

end APFOne.TiedHops
