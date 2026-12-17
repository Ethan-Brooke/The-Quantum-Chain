/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 717; research, record 196)
name: APFOne_the_k4_target_at_a_pair_of_places_the_models_two_ways_meet_it_each_ways_turn_and_makings_generate_every_move_turns_alone_or_makings_alone_do_not
title: The K4 target at a pair of places: the supplied model's two ways meet it; each way's turn and makings generate
 every move of the joint that goes with sums and with the common quarter turn; turns with the knock alone, or makings
 with the knock alone, do not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: B30 of Sib's list (Sib 477, 2026-12-14); the author to the builder, 2026-12-14 08:38 Pacific: "Let's get
 this sorted out." Built on the definitions of this pass and on Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5.
status: PROVED (standard axioms), of the SUPPLIED joint of Def_APFPaper6_TwoWaysAtAPlace.
statement: in words. A move of the joint goes with sums and with the common quarter turn (GoesWith).
 1. Such a move goes with whole multiples, and with Gaussian multiples (a whole multiple plus a whole multiple of
    the quarter turn).
 2. Every joint is a sum of Gaussian multiples of the four unit joints.
 3. So every such move is the sum of four products, each a move of the first way after a move of the second.
 4. So if every move of each way is in the ring a set of moves generates, every such move is.
 5. The model's two ways meet the K4 target: actFirst and actSecond are embeddings (they keep composites and sums,
    and tell different operations apart), commute (25), are unital (26), send each way's own quarter turn to the
    joint's common quarter turn (27), and generate every such move (28).
 6. In a ring that holds the common quarter turn, a move of the first way is a sum of Gaussian multiples of its four
    unit moves; likewise the second.
 7. Each way's turn and makings, by themselves, generate the common quarter turn: the same quarter turn from either
    way.
 8. Each way's turn and makings generate its four unit moves, so every move of that way.
 9. So the turns and makings of the two ways generate every move of the joint that goes with sums and with the
    common quarter turn; and a turn or making of one way commutes with a turn or making of the other.
 10. If every move of a set goes with a move of the first way, so does every move the set generates.
 11. Turns with the knock alone do not generate the first way's making: all they generate goes with the first
     way's turn, and the making does not. Makings with the knock alone do not generate the first way's turn, for
     the same reason with the two exchanged. So neither set meets clause 28.
 12. On the grid, the making by either way at a pair of places is the making here (TwoWays.gainFirst,
     TwoWays.gainSecond).
note: What 11 and 12 say for the tied grid. At a pair of places the grid's own making is a move of 7 to 9, but its
 turn comes only inside a tick, with a hop to the next places: no fragment of the grid turns a way at a pair of
 places and stays there. Clause 28 at a pair of places asks for both, so the target is met by the supplied moves
 and is not yet met by the grid's fragments; reading a turn at a pair of places off the ticks is the open step. The
 joint itself is supplied (Def_APFPaper6_TwoWaysAtAPlace, not ruled). Research row: not an installed count change
 (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheK4TargetAtAPairOfPlacesTheRingAWaysMovesGenerateTheFourClausesAndTheGridsTurnsAndMakingsAsMovesOfEachWay
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Theorems.Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.TwoWays

namespace APFOne.TheK4Target

/-- A move of the ring stays in it when written another way. -/
theorem generated_of_eq {S : (Joint2 → Joint2) → Prop} {f g : Joint2 → Joint2}
    (hf : Generated S f) (e : ∀ J, f J = g J) : Generated S g := by
  have hfg : f = g := funext e
  exact hfg ▸ hf

/-! ### 1. Whole and Gaussian multiples -/

theorem a_whole_multiple_of_a_generated_move_is_generated {S : (Joint2 → Joint2) → Prop}
    {f : Joint2 → Joint2} (hf : Generated S f) (n : ℤ) : Generated S (fun J => jcmul n 0 (f J)) := by
  refine Int.induction_on n ?_ ?_ ?_
  · exact generated_of_eq (Generated.add hf (Generated.neg hf)) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jneg, jcmul, cmul, nadd] <;> ring)
  · intro i ih
    exact generated_of_eq (Generated.add ih hf) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd] <;> ring)
  · intro i ih
    exact generated_of_eq (Generated.add ih (Generated.neg hf)) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jneg, jcmul, cmul, nadd] <;> ring)

theorem a_gaussian_multiple_of_a_generated_move_is_generated {S : (Joint2 → Joint2) → Prop}
    {f : Joint2 → Joint2} (hf : Generated S f) (hq : Generated S jquarter) (c1 c2 : ℤ) :
    Generated S (fun J => jcmul c1 c2 (f J)) :=
  generated_of_eq (Generated.add (a_whole_multiple_of_a_generated_move_is_generated hf c1)
      (a_whole_multiple_of_a_generated_move_is_generated (Generated.comp hq hf) c2)) (fun J => by
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [jadd, jcmul, cmul, nadd, jquarter, quarter, Function.comp] <;> ring)

theorem a_joint_that_is_its_own_double_is_nought (w : Joint2) (k : w = jadd w w) :
    w = (zero4, zero4) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩⟩ := w
  simp only [jadd, nadd, Prod.mk.injEq, Num4.mk.injEq] at k
  simp only [zero4, Prod.mk.injEq, Num4.mk.injEq]
  omega

/-- 1. A move that goes with sums goes with whole multiples. -/
theorem a_move_that_goes_with_sums_goes_with_whole_multiples {h : Joint2 → Joint2} (hh : GoesWith h)
    (n : ℤ) (J : Joint2) : h (jcmul n 0 J) = jcmul n 0 (h J) := by
  refine Int.induction_on n ?_ ?_ ?_
  · have hz : jcmul 0 0 J = (zero4, zero4) := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jcmul, cmul, zero4] <;> ring
    have k := hh.1 (zero4, zero4) (zero4, zero4)
    have hzz : jadd (zero4, zero4) (zero4, zero4) = (zero4, zero4) := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, nadd, zero4] <;> ring
    rw [hzz] at k
    rw [hz, a_joint_that_is_its_own_double_is_nought _ k]
    generalize h J = w
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [jcmul, cmul, zero4] <;> ring
  · intro i ih
    have e : jcmul ((i : ℤ) + 1) 0 J = jadd (jcmul (i : ℤ) 0 J) J := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd] <;> ring
    rw [e, hh.1, ih]
    generalize h J = w
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd] <;> ring
  · intro i ih
    have e : jcmul (-(i : ℤ)) 0 J = jadd (jcmul (-(i : ℤ) - 1) 0 J) J := by
      refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd] <;> ring
    have k := hh.1 (jcmul (-(i : ℤ) - 1) 0 J) J
    rw [← e, ih] at k
    revert k
    generalize h (jcmul (-(i : ℤ) - 1) 0 J) = w
    generalize h J = v
    intro k
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩⟩ := w
    obtain ⟨⟨b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩⟩ := v
    simp only [jadd, jcmul, cmul, nadd, Prod.mk.injEq, Num4.mk.injEq] at k ⊢
    obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7, k8⟩⟩ := k
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- 1. A move that goes with sums and with the common quarter turn goes with Gaussian multiples. -/
theorem a_move_that_goes_with_sums_and_the_quarter_turn_goes_with_gaussian_multiples
    {h : Joint2 → Joint2} (hh : GoesWith h) (c1 c2 : ℤ) (J : Joint2) :
    h (jcmul c1 c2 J) = jcmul c1 c2 (h J) := by
  have e : jcmul c1 c2 J = jadd (jcmul c1 0 J) (jcmul c2 0 (jquarter J)) := by
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd, jquarter, quarter] <;> ring
  rw [e, hh.1, a_move_that_goes_with_sums_goes_with_whole_multiples hh,
    a_move_that_goes_with_sums_goes_with_whole_multiples hh, hh.2]
  generalize h J = w
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, jcmul, cmul, nadd, jquarter, quarter] <;> ring

/-! ### 2 to 4. Every such move is a sum of four products -/

/-- 2. Every joint is a sum of Gaussian multiples of the four unit joints. -/
theorem every_joint_is_a_sum_of_gaussian_multiples_of_the_four_unit_joints (J : Joint2) :
    J = jadd (jadd (jcmul J.1.r J.1.x unitJoint00) (jcmul J.1.y J.1.z unitJoint01))
      (jadd (jcmul J.2.r J.2.x unitJoint10) (jcmul J.2.y J.2.z unitJoint11)) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [jadd, jcmul, cmul, nadd, unitJoint00, unitJoint01, unitJoint10, unitJoint11, unitTop,
      unitBottom, zero4] <;> ring

/-- 3. Every move that goes with sums and with the common quarter turn is the sum of four products of a
move of the first way after a move of the second. -/
theorem every_such_move_is_a_sum_of_four_products_of_a_move_of_each_way (h : Joint2 → Joint2)
    (hh : GoesWith h) (J : Joint2) : h J = fourTerm h J := by
  have key : h J = jadd (jadd (jcmul J.1.r J.1.x (h unitJoint00)) (jcmul J.1.y J.1.z (h unitJoint01)))
      (jadd (jcmul J.2.r J.2.x (h unitJoint10)) (jcmul J.2.y J.2.z (h unitJoint11))) := by
    conv_lhs => rw [every_joint_is_a_sum_of_gaussian_multiples_of_the_four_unit_joints J]
    rw [hh.1, hh.1, hh.1,
      a_move_that_goes_with_sums_and_the_quarter_turn_goes_with_gaussian_multiples hh,
      a_move_that_goes_with_sums_and_the_quarter_turn_goes_with_gaussian_multiples hh,
      a_move_that_goes_with_sums_and_the_quarter_turn_goes_with_gaussian_multiples hh,
      a_move_that_goes_with_sums_and_the_quarter_turn_goes_with_gaussian_multiples hh]
  rw [key]
  unfold fourTerm
  generalize h unitJoint00 = v00
  generalize h unitJoint01 = v01
  generalize h unitJoint10 = v10
  generalize h unitJoint11 = v11
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [jadd, jcmul, cmul, nadd, actFirst, actSecond, opOn, readTop, readBottom, unitTop,
      unitBottom, zero4] <;> ring

/-- 4. If every move of each way is generated, so is every move that goes with sums and with the common
quarter turn. -/
theorem if_every_move_of_each_way_is_generated_so_is_every_move_that_goes_with_the_quarter_turn
    {S : (Joint2 → Joint2) → Prop} (h1 : ∀ A B : Num4, Generated S (actFirst A B))
    (h2 : ∀ C D : Num4, Generated S (actSecond C D)) (h : Joint2 → Joint2) (hh : GoesWith h) :
    Generated S h :=
  generated_of_eq
    (Generated.add
      (Generated.add
        (Generated.comp (h1 (readTop (h unitJoint00)) (readTop (h unitJoint10))) (h2 unitTop zero4))
        (Generated.comp (h1 (readBottom (h unitJoint00)) (readBottom (h unitJoint10)))
          (h2 unitBottom zero4)))
      (Generated.add
        (Generated.comp (h1 (readTop (h unitJoint01)) (readTop (h unitJoint11))) (h2 zero4 unitTop))
        (Generated.comp (h1 (readBottom (h unitJoint01)) (readBottom (h unitJoint11)))
          (h2 zero4 unitBottom))))
    (fun J => (every_such_move_is_a_sum_of_four_products_of_a_move_of_each_way h hh J).symm)

/-! ### 5. The model's two ways meet the target -/

/-- 5. The supplied model's two ways meet the K4 target. -/
theorem the_models_two_ways_meet_the_k4_target : K4Target actFirst actSecond := by
  refine ⟨fun A B A' B' => ⟨?_, ?_⟩, fun A B A' B' J => ⟨?_, ?_⟩, fun A B A' B' => ⟨?_, ?_⟩,
    fun A B C D => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h hh => ?_⟩
  · funext J
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, opOn, cmul, nadd, Function.comp] <;> ring
  · funext J
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [actSecond, opOn, cmul, nadd, Function.comp] <;> ring
  · refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, jadd, cmul, nadd] <;> ring
  · refine Prod.ext ?_ ?_ <;> ext <;> simp only [actSecond, opOn, jadd, cmul, nadd] <;> ring
  · intro e
    have e1 := congrFun e unitJoint00
    have e2 := congrFun e unitJoint10
    simp only [actFirst, cmul, nadd, unitJoint00, unitJoint10, unitTop, zero4, Prod.mk.injEq,
      Num4.mk.injEq, mul_one, mul_zero, sub_zero, add_zero, zero_add] at e1 e2
    obtain ⟨⟨a1, a2, -, -⟩, ⟨a3, a4, -, -⟩⟩ := e1
    obtain ⟨⟨b1, b2, -, -⟩, ⟨b3, b4, -, -⟩⟩ := e2
    exact ⟨Num4.ext a1 a2 a3 a4, Num4.ext b1 b2 b3 b4⟩
  · intro e
    have e1 := congrFun e unitJoint00
    have e2 := congrFun e unitJoint01
    simp only [actSecond, opOn, cmul, nadd, unitJoint00, unitJoint01, unitTop, unitBottom, zero4,
      Prod.mk.injEq, Num4.mk.injEq, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      at e1 e2
    exact ⟨Num4.ext e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2, Num4.ext e2.1.1 e2.1.2.1 e2.1.2.2.1 e2.1.2.2.2⟩
  · funext J
    exact operations_on_the_two_ways_commute A B C D J
  · funext J
    exact (doing_nothing_to_a_way_leaves_the_joint J).1
  · funext J
    exact (doing_nothing_to_a_way_leaves_the_joint J).2
  · funext J
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [actFirst, cmul, nadd, jquarter, quarter, unitTop, unitBottom] <;> ring
  · funext J
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [actSecond, opOn, cmul, nadd, jquarter, quarter, unitTop, unitBottom] <;> ring
  · exact if_every_move_of_each_way_is_generated_so_is_every_move_that_goes_with_the_quarter_turn
      (fun A B => Generated.mem (Or.inl ⟨A, B, rfl⟩)) (fun C D => Generated.mem (Or.inr ⟨C, D, rfl⟩)) h hh

/-! ### 6. A move of a way from its four unit moves -/

/-- 6. A move of the first way is a sum of Gaussian multiples of its four unit moves. -/
theorem a_move_of_the_first_way_is_generated_by_its_four_unit_moves {S : (Joint2 → Joint2) → Prop}
    (hq : Generated S jquarter) (h00 : Generated S (actFirst unitTop zero4))
    (h10 : Generated S (actFirst unitBottom zero4)) (h01 : Generated S (actFirst zero4 unitTop))
    (h11 : Generated S (actFirst zero4 unitBottom)) (A B : Num4) : Generated S (actFirst A B) :=
  generated_of_eq
    (Generated.add
      (Generated.add (a_gaussian_multiple_of_a_generated_move_is_generated h00 hq A.r A.x)
        (a_gaussian_multiple_of_a_generated_move_is_generated h10 hq A.y A.z))
      (Generated.add (a_gaussian_multiple_of_a_generated_move_is_generated h01 hq B.r B.x)
        (a_gaussian_multiple_of_a_generated_move_is_generated h11 hq B.y B.z)))
    (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [jadd, jcmul, cmul, nadd, actFirst, unitTop, unitBottom, zero4] <;> ring)

/-- 6. A move of the second way is a sum of Gaussian multiples of its four unit moves. -/
theorem a_move_of_the_second_way_is_generated_by_its_four_unit_moves {S : (Joint2 → Joint2) → Prop}
    (hq : Generated S jquarter) (h00 : Generated S (actSecond unitTop zero4))
    (h10 : Generated S (actSecond unitBottom zero4)) (h01 : Generated S (actSecond zero4 unitTop))
    (h11 : Generated S (actSecond zero4 unitBottom)) (C D : Num4) : Generated S (actSecond C D) :=
  generated_of_eq
    (Generated.add
      (Generated.add (a_gaussian_multiple_of_a_generated_move_is_generated h00 hq C.r C.x)
        (a_gaussian_multiple_of_a_generated_move_is_generated h10 hq C.y C.z))
      (Generated.add (a_gaussian_multiple_of_a_generated_move_is_generated h01 hq D.r D.x)
        (a_gaussian_multiple_of_a_generated_move_is_generated h11 hq D.y D.z)))
    (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [jadd, jcmul, cmul, nadd, actSecond, opOn, unitTop, unitBottom, zero4] <;> ring)

/-! ### 7 to 9. Each way's turn and makings -/

/-- 7. The first way's turn and makings, by themselves, generate the common quarter turn. -/
theorem the_first_ways_turn_and_makings_generate_the_common_quarter_turn :
    Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) jquarter := by
  have hR : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) wayTurn1 :=
    Generated.mem (Or.inl rfl)
  have hT : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (wayMake1 true) :=
    Generated.mem (Or.inr ⟨true, rfl⟩)
  have hF : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (wayMake1 false) :=
    Generated.mem (Or.inr ⟨false, rfl⟩)
  exact generated_of_eq
    (Generated.add
      (Generated.add (Generated.comp (Generated.comp (Generated.comp hT hR) hR) hT) (Generated.neg hT))
      (Generated.add (Generated.comp (Generated.comp (Generated.comp hF hR) hR) hF) hF))
    (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [jadd, jneg, jcmul, cmul, nadd, jquarter, quarter, actFirst, wayTurn1, wayMake1,
          APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, unitTop, unitBottom,
          Function.comp] <;> ring)

/-- 7. The second way's turn and makings, by themselves, generate the same common quarter turn. -/
theorem the_second_ways_turn_and_makings_generate_the_common_quarter_turn :
    Generated (fun f => f = wayTurn2 ∨ ∃ s : Bool, f = wayMake2 s) jquarter := by
  have hR : Generated (fun f => f = wayTurn2 ∨ ∃ s : Bool, f = wayMake2 s) wayTurn2 :=
    Generated.mem (Or.inl rfl)
  have hT : Generated (fun f => f = wayTurn2 ∨ ∃ s : Bool, f = wayMake2 s) (wayMake2 true) :=
    Generated.mem (Or.inr ⟨true, rfl⟩)
  have hF : Generated (fun f => f = wayTurn2 ∨ ∃ s : Bool, f = wayMake2 s) (wayMake2 false) :=
    Generated.mem (Or.inr ⟨false, rfl⟩)
  exact generated_of_eq
    (Generated.add
      (Generated.add (Generated.comp (Generated.comp (Generated.comp hT hR) hR) hT) (Generated.neg hT))
      (Generated.add (Generated.comp (Generated.comp (Generated.comp hF hR) hR) hF) hF))
    (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [jadd, jneg, jcmul, cmul, nadd, jquarter, quarter, actSecond, opOn, wayTurn2,
          wayMake2, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, unitTop, unitBottom,
          Function.comp] <;> ring)

/-- A ring generated by fewer moves is held by the ring of more. -/
theorem generated_of_fewer {S T : (Joint2 → Joint2) → Prop} (hST : ∀ f, S f → T f)
    {g : Joint2 → Joint2} (hg : Generated S g) : Generated T g := by
  induction hg with
  | mem hf => exact Generated.mem (hST _ hf)
  | one => exact Generated.one
  | comp _ _ ihf ihg => exact Generated.comp ihf ihg
  | add _ _ ihf ihg => exact Generated.add ihf ihg
  | neg _ ih => exact Generated.neg ih

/-- 8. The turns and makings generate every move of the first way. -/
theorem the_turns_and_makings_generate_every_move_of_the_first_way (A B : Num4) :
    Generated TurnsAndMakings (actFirst A B) := by
  have hq : Generated TurnsAndMakings jquarter :=
    generated_of_fewer (fun f hf => by
      rcases hf with h | ⟨s, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨s, h⟩))) the_first_ways_turn_and_makings_generate_the_common_quarter_turn
  have hR : Generated TurnsAndMakings wayTurn1 := Generated.mem (Or.inl rfl)
  have hT : Generated TurnsAndMakings (wayMake1 true) := Generated.mem (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩)))
  have hF : Generated TurnsAndMakings (wayMake1 false) :=
    Generated.mem (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩)))
  refine a_move_of_the_first_way_is_generated_by_its_four_unit_moves hq ?_ ?_ ?_ ?_ A B
  · exact generated_of_eq hT (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actFirst, wayMake1, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom,
          zero4])
  · exact generated_of_eq (Generated.comp (Generated.comp hF hR) hT) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actFirst, wayMake1, wayTurn1, APFPaper6.MarkWorld.partOn, APFPaper6.MarkWorld.relay,
          cmul, nadd, unitTop, unitBottom, zero4, Function.comp] <;> ring)
  · exact generated_of_eq
      (Generated.neg (Generated.comp hq (Generated.comp (Generated.comp hT hR) hF))) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actFirst, wayMake1, wayTurn1, APFPaper6.MarkWorld.partOn, APFPaper6.MarkWorld.relay,
          jneg, jcmul, jquarter, quarter, cmul, nadd, unitTop, unitBottom, zero4, Function.comp] <;> ring)
  · exact generated_of_eq hF (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actFirst, wayMake1, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom,
          zero4])

/-- 8. The turns and makings generate every move of the second way. -/
theorem the_turns_and_makings_generate_every_move_of_the_second_way (C D : Num4) :
    Generated TurnsAndMakings (actSecond C D) := by
  have hq : Generated TurnsAndMakings jquarter :=
    generated_of_fewer (fun f hf => by
      rcases hf with h | ⟨s, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨s, h⟩))) the_second_ways_turn_and_makings_generate_the_common_quarter_turn
  have hR : Generated TurnsAndMakings wayTurn2 := Generated.mem (Or.inr (Or.inl rfl))
  have hT : Generated TurnsAndMakings (wayMake2 true) := Generated.mem (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩)))
  have hF : Generated TurnsAndMakings (wayMake2 false) :=
    Generated.mem (Or.inr (Or.inr (Or.inr ⟨false, rfl⟩)))
  refine a_move_of_the_second_way_is_generated_by_its_four_unit_moves hq ?_ ?_ ?_ ?_ C D
  · exact generated_of_eq hT (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actSecond, opOn, wayMake2, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom,
          zero4])
  · exact generated_of_eq (Generated.comp (Generated.comp hF hR) hT) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actSecond, opOn, wayMake2, wayTurn2, APFPaper6.MarkWorld.partOn,
          APFPaper6.MarkWorld.relay, cmul, nadd, unitTop, unitBottom, zero4, Function.comp] <;> ring)
  · exact generated_of_eq
      (Generated.neg (Generated.comp hq (Generated.comp (Generated.comp hT hR) hF))) (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actSecond, opOn, wayMake2, wayTurn2, APFPaper6.MarkWorld.partOn,
          APFPaper6.MarkWorld.relay, jneg, jcmul, jquarter, quarter, cmul, nadd, unitTop, unitBottom,
          zero4, Function.comp] <;> ring)
  · exact generated_of_eq hF (fun J => by
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [actSecond, opOn, wayMake2, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom,
          zero4])

/-- 9. The turns and makings of the two ways generate every move of the joint that goes with sums and with
the common quarter turn (clause 28 for these moves). -/
theorem the_turns_and_makings_generate_every_move_that_goes_with_the_quarter_turn (h : Joint2 → Joint2)
    (hh : GoesWith h) : Generated TurnsAndMakings h :=
  if_every_move_of_each_way_is_generated_so_is_every_move_that_goes_with_the_quarter_turn
    the_turns_and_makings_generate_every_move_of_the_first_way
    the_turns_and_makings_generate_every_move_of_the_second_way h hh

/-- 9. A turn or making of the first way commutes with a turn or making of the second (clause 25 for these
moves). -/
theorem a_turn_or_making_of_one_way_commutes_with_one_of_the_other (f g : Joint2 → Joint2)
    (hf : f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (hg : g = wayTurn2 ∨ ∃ s : Bool, g = wayMake2 s)
    (J : Joint2) : f (g J) = g (f J) := by
  rcases hf with rfl | ⟨s, rfl⟩ <;> rcases hg with rfl | ⟨t, rfl⟩ <;>
    exact operations_on_the_two_ways_commute _ _ _ _ J

/-! ### 10 and 11. What turns alone, or makings alone, generate -/

/-- 10. If every move of a set goes with a move of the first way, so does every move it generates. -/
theorem every_generated_move_goes_with_what_every_generator_goes_with {S : (Joint2 → Joint2) → Prop}
    (A B : Num4) (hS : ∀ f, S f → ∀ J, f (actFirst A B J) = actFirst A B (f J))
    {g : Joint2 → Joint2} (hg : Generated S g) : ∀ J, g (actFirst A B J) = actFirst A B (g J) := by
  induction hg with
  | mem hf => exact hS _ hf
  | one => intro J; rfl
  | comp _ _ ihf ihg =>
    intro J
    simp only [Function.comp]
    rw [ihg, ihf]
  | @add f g _ _ ihf ihg =>
    intro J
    show jadd (f (actFirst A B J)) (g (actFirst A B J)) = actFirst A B (jadd (f J) (g J))
    rw [ihf, ihg]
    generalize f J = a
    generalize g J = b
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, jadd, cmul, nadd] <;> ring
  | @neg f _ ih =>
    intro J
    show jneg (f (actFirst A B J)) = actFirst A B (jneg (f J))
    rw [ih]
    generalize f J = a
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, jneg, jcmul, cmul, nadd] <;> ring

/-- 11. Turns with the knock alone do not generate the first way's making. -/
theorem turns_with_the_knock_alone_do_not_generate_the_first_ways_making :
    ¬ Generated TurnsAndKnock (wayMake1 true) := by
  intro hg
  have key := every_generated_move_goes_with_what_every_generator_goes_with
    (APFPaper6.MarkWorld.relay unitTop) (APFPaper6.MarkWorld.relay unitBottom) (fun f hf J => by
      rcases hf with rfl | rfl | rfl
      · rfl
      · exact (operations_on_the_two_ways_commute _ _ _ _ J).symm
      · refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, jquarter, quarter, cmul, nadd] <;> ring) hg unitJoint00
  have k := congrArg (fun v : Joint2 => v.2.r) key
  simp [wayMake1, actFirst, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, cmul, nadd,
    unitJoint00, unitTop, unitBottom, zero4] at k

/-- 11. Makings with the knock alone do not generate the first way's turn. -/
theorem makings_with_the_knock_alone_do_not_generate_the_first_ways_turn :
    ¬ Generated MakingsAndKnock wayTurn1 := by
  intro hg
  have key := every_generated_move_goes_with_what_every_generator_goes_with
    (APFPaper6.MarkWorld.partOn true unitTop) (APFPaper6.MarkWorld.partOn true unitBottom) (fun f hf J => by
      rcases hf with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
      · cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [wayMake1, actFirst, APFPaper6.MarkWorld.partOn, unitTop, unitBottom, cmul, nadd] <;>
          ring
      · exact (operations_on_the_two_ways_commute _ _ _ _ J).symm
      · refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, jquarter, quarter, cmul, nadd] <;> ring) hg unitJoint00
  have k := congrArg (fun v : Joint2 => v.2.r) key
  simp [wayTurn1, actFirst, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, cmul, nadd,
    unitJoint00, unitTop, unitBottom, zero4] at k

/-- 11. The first way's making goes with sums and with the common quarter turn. -/
theorem the_first_ways_making_goes_with_the_quarter_turn (s : Bool) : GoesWith (wayMake1 s) :=
  ⟨fun J K => by
    cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [wayMake1, actFirst, jadd, APFPaper6.MarkWorld.partOn, unitTop, unitBottom, cmul, nadd] <;>
      ring,
   fun J => by
    cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [wayMake1, actFirst, jquarter, quarter, APFPaper6.MarkWorld.partOn, unitTop, unitBottom,
        cmul, nadd] <;> ring⟩

/-- 11. The first way's turn goes with sums and with the common quarter turn. -/
theorem the_first_ways_turn_goes_with_the_quarter_turn : GoesWith wayTurn1 :=
  ⟨fun J K => by
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [wayTurn1, actFirst, jadd, APFPaper6.MarkWorld.relay, unitTop, unitBottom, cmul, nadd] <;>
      ring,
   fun J => by
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [wayTurn1, actFirst, jquarter, quarter, APFPaper6.MarkWorld.relay, unitTop, unitBottom,
        cmul, nadd] <;> ring⟩

/-- 11. So turns with the knock alone miss clause 28, and so do makings with the knock alone. -/
theorem neither_turns_with_the_knock_nor_makings_with_the_knock_meet_clause_28 :
    (¬ ∀ h : Joint2 → Joint2, GoesWith h → Generated TurnsAndKnock h) ∧
      ¬ ∀ h : Joint2 → Joint2, GoesWith h → Generated MakingsAndKnock h :=
  ⟨fun H => turns_with_the_knock_alone_do_not_generate_the_first_ways_making
      (H _ (the_first_ways_making_goes_with_the_quarter_turn true)),
   fun H => makings_with_the_knock_alone_do_not_generate_the_first_ways_turn
      (H _ the_first_ways_turn_goes_with_the_quarter_turn)⟩

/-! ### 12. The grid's making at a pair of places -/

/-- 12. The grid's making by the first way, at a pair of places, is the first way's making here; likewise the
second. -/
theorem the_grids_making_at_a_pair_of_places_is_the_making_here (s : Bool) (J : Joint2) :
    gainFirst s J = wayMake1 s J ∧ gainSecond s J = wayMake2 s J := by
  constructor <;> cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gainFirst, gainSecond, wayMake1, wayMake2, actFirst, actSecond, opOn,
      APFPaper6.MarkWorld.partOn, unitTop, unitBottom, cmul, nadd] <;> ring

end APFOne.TheK4Target
