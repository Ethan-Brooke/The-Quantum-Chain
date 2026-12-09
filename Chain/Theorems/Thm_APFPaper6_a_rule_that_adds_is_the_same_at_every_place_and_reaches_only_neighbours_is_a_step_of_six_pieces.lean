/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces
title: Twice a rule that adds, takes multiples through, goes with the quarter turn, is the same at every place and reaches only neighbours is a step of six pieces, one for each neighbour and the same six at every place; where a half is at hand the rule itself is; every step of six pieces is such a rule; and with whole parts taking multiples through follows from adding
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "yes" of 2026-11-21 10:59 HST to this seat's question "Shall I take the owed direction
 next: that a rule which adds, is the same at every place and reaches only neighbours has to be a step of
 pieces?" (a direction; no ruling). His rulings of 2026-11-21 10:31 HST (the same at every place; only a
 neighbouring place), of 2026-11-20 13:28 HST (a way's carrying goes with the quarter turn) and of
 2026-11-19 13:31 HST (one two-part number and nothing more), each this seat's record.
 Def_APFPaper6_ARuleThatAddsAndAStepOfSixPieces (this pass); the theorem files of passes 161 and 166.
consumes_inputs: none.
standing: PROVED, on the named conditions, with parts in any commutative ring. Nothing here is derived from
 the declared inputs. The conditions are conditions: that a rule adds is typed from rulings only in the
 general setting of passes 112 to 115, and that the quarter turn of a two-part number is the product
 with the first unit on the far side is this seat's reading, NOT RULED.
statement:
 (a_piece_adds_takes_multiples_through_and_goes_with_the_quarter_turn) every piece does.
 (twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece) for a map f of numbers
 that adds, takes multiples through and goes with the quarter turn: f q + f q is the piece read off f,
 acting on q.
 (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere),
 (a_pattern_with_a_number_at_one_place_goes_with_sums_multiples_and_the_quarter_turn),
 (moving_the_places_moves_a_pattern_with_a_number_at_one_place): what the names say.
 (a_rule_that_is_the_same_at_every_place_does_to_a_moved_number_what_it_does_to_the_number) and
 (a_rule_that_is_the_same_at_every_place_does_at_every_place_what_it_does_at_the_first): a rule that is
 the same at every place gives, for a number at a neighbour of any place, what it gives at (0, 0, 0)
 for that number at the like neighbour.
 (the_numbers_at_the_six_neighbours_set_one_at_a_time_and_added_agree_with_the_pattern_at_each_neighbour).
 (a_rule_that_adds_and_reaches_only_neighbours_is_the_sum_of_what_it_does_to_each_neighbour).
 (what_a_rule_that_adds_does_to_a_number_at_one_place_adds).
 (twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces)
 THE THEOREM: for R with AddsOnPatterns, SameAtEveryPlace and ReachesOnlyNeighbours, R Q x + R Q x is
 sixPieces (piecesOf R) Q x, for every pattern Q and place x.
 (a_piece_times_a_number_acts_as_the_piece_times_the_number).
 (where_a_half_is_at_hand_such_a_rule_is_a_step_of_six_pieces) with a number half such that twice it is
 one, R itself is the step of the six pieces, each times half.
 (a_step_of_six_pieces_adds_is_the_same_at_every_place_and_reaches_only_neighbours) THE OTHER WAY ROUND,
 for any six pieces.
 (a_record_of_the_rule_on_file_is_a_step_of_six_pieces_with_four_of_them_nothing) for the records along
 the three axes.
 (with_whole_parts_a_rule_that_adds_takes_whole_multiples_through) and
 (with_whole_parts_the_theorem_needs_adding_and_the_quarter_turn_only).
 CONTROL (without_the_quarter_turn_a_map_that_adds_need_not_be_a_piece) with whole parts, the product
 with the unit of the second axis on the far side adds and takes multiples through, and twice it is the
 action of no piece. So the condition on the quarter turn cannot be dropped.
not_claimed: that a rule adds, or goes with the quarter turn, on the grid world's own data (CONDITIONS);
 that the six pieces are two along one axis (still put in); which pieces they are; that the pieces of a
 rule are the only six that give it; anything about places that hold, the weight, or the inputs.
-/
import Definitions.Def_APFPaper6_ARuleThatAddsAndAStepOfSixPieces
import Theorems.Thm_APFPaper6_each_record_of_the_rule_is_the_same_at_every_place_and_reaches_only_neighbours
import Theorems.Thm_APFPaper6_our_step_on_the_eight_corners_meets_the_published_conditions_and_is_three_records_of_the_rule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem a_piece_adds_takes_multiples_through_and_goes_with_the_quarter_turn (P : PieceK K) :
    AddsOnNumbers (pact P) := by
  refine ⟨fun p q => ?_, fun t q => ?_, fun q => ?_⟩ <;>
    (ext <;> simp only [pact, plusK, scaleK, quarterTurnK, qmulK] <;> ring)

theorem twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
    (f : NumK K → NumK K) (h : AddsOnNumbers f) (q : NumK K) :
    plusK (f q) (f q) = pact (pieceOf f) q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq : q = plusK (plusK (scaleK q.r ⟨1, 0, 0, 0⟩) (scaleK q.x (quarterTurnK ⟨1, 0, 0, 0⟩)))
      (plusK (scaleK q.y ⟨0, 0, 1, 0⟩) (scaleK (-q.z) (quarterTurnK ⟨0, 0, 1, 0⟩))) := by
    ext <;> simp only [plusK, scaleK, quarterTurnK, qmulK] <;> ring
  have e : f q = plusK
      (plusK (scaleK q.r (f ⟨1, 0, 0, 0⟩)) (scaleK q.x (quarterTurnK (f ⟨1, 0, 0, 0⟩))))
      (plusK (scaleK q.y (f ⟨0, 0, 1, 0⟩)) (scaleK (-q.z) (quarterTurnK (f ⟨0, 0, 1, 0⟩)))) := by
    calc f q = f (plusK (plusK (scaleK q.r ⟨1, 0, 0, 0⟩) (scaleK q.x (quarterTurnK ⟨1, 0, 0, 0⟩)))
          (plusK (scaleK q.y ⟨0, 0, 1, 0⟩) (scaleK (-q.z) (quarterTurnK ⟨0, 0, 1, 0⟩)))) :=
          congrArg f hq
      _ = _ := by rw [h1, h1, h1, h2, h2, h2, h2, h3, h3]
  rw [e]
  ext <;> simp only [pact, pieceOf, plusK, minusK, negK, scaleK, quarterTurnK, qmulK] <;> ring

theorem a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere
    (n m : V3) (q : NumK K) :
    onlyAt n q n = q
      ∧ (¬(m.x = n.x ∧ m.y = n.y ∧ m.z = n.z) → onlyAt n q m = ⟨0, 0, 0, 0⟩) := by
  refine ⟨?_, fun h => ?_⟩
  · show (if n.x = n.x ∧ n.y = n.y ∧ n.z = n.z then q else ⟨0, 0, 0, 0⟩) = q
    exact if_pos ⟨rfl, rfl, rfl⟩
  · show (if m.x = n.x ∧ m.y = n.y ∧ m.z = n.z then q else ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩
    exact if_neg h

theorem a_pattern_with_a_number_at_one_place_goes_with_sums_multiples_and_the_quarter_turn
    (n : V3) (p q : NumK K) (t : K) :
    onlyAt n (plusK p q) = (fun y => plusK (onlyAt n p y) (onlyAt n q y))
      ∧ onlyAt n (scaleK t q) = (fun y => scaleK t (onlyAt n q y))
      ∧ onlyAt n (quarterTurnK q) = (fun y => quarterTurnK (onlyAt n q y)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (funext y
     by_cases hc : y.x = n.x ∧ y.y = n.y ∧ y.z = n.z
     · simp only [onlyAt, if_pos hc]
     · simp only [onlyAt, if_neg hc]
       ext <;> simp only [plusK, scaleK, quarterTurnK, qmulK] <;> ring)

theorem moving_the_places_moves_a_pattern_with_a_number_at_one_place (d n : V3) (q : NumK K) :
    (fun y => onlyAt (movedBy d n) q (movedBy d y)) = onlyAt n q := by
  funext y
  show (if (movedBy d y).x = (movedBy d n).x ∧ (movedBy d y).y = (movedBy d n).y
        ∧ (movedBy d y).z = (movedBy d n).z then q else ⟨0, 0, 0, 0⟩)
      = (if y.x = n.x ∧ y.y = n.y ∧ y.z = n.z then q else ⟨0, 0, 0, 0⟩)
  refine if_congr ?_ rfl rfl
  show (y.x + d.x = n.x + d.x ∧ y.y + d.y = n.y + d.y ∧ y.z + d.z = n.z + d.z)
      ↔ (y.x = n.x ∧ y.y = n.y ∧ y.z = n.z)
  constructor
  · intro h
    have h1 := h.1
    have h2 := h.2.1
    have h3 := h.2.2
    exact ⟨by omega, by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2.1
    have h3 := h.2.2
    exact ⟨by omega, by omega, by omega⟩

theorem a_rule_that_is_the_same_at_every_place_does_to_a_moved_number_what_it_does_to_the_number
    (R : (V3 → NumK K) → V3 → NumK K) (hA : SameAtEveryPlace R) (d n m : V3) (q : NumK K) :
    R (onlyAt (movedBy d n) q) (movedBy d m) = R (onlyAt n q) m := by
  have h := hA d (onlyAt (movedBy d n) q) m
  have e := moving_the_places_moves_a_pattern_with_a_number_at_one_place d n q
  calc R (onlyAt (movedBy d n) q) (movedBy d m)
      = R (fun y => onlyAt (movedBy d n) q (movedBy d y)) m := h.symm
    _ = R (onlyAt n q) m := congrArg (fun F => R F m) e

theorem a_rule_that_is_the_same_at_every_place_does_at_every_place_what_it_does_at_the_first
    (R : (V3 → NumK K) → V3 → NumK K) (hA : SameAtEveryPlace R) (x : V3) (q : NumK K) :
    R (onlyAt (hopBack 0 x) q) x = R (onlyAt (hopBack 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩
      ∧ R (onlyAt (hopOn 0 x) q) x = R (onlyAt (hopOn 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩
      ∧ R (onlyAt (hopBack 1 x) q) x = R (onlyAt (hopBack 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩
      ∧ R (onlyAt (hopOn 1 x) q) x = R (onlyAt (hopOn 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩
      ∧ R (onlyAt (hopBack 2 x) q) x = R (onlyAt (hopBack 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩
      ∧ R (onlyAt (hopOn 2 x) q) x = R (onlyAt (hopOn 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩ := by
  have hx : movedBy x ⟨0, 0, 0⟩ = x := by ext <;> simp only [movedBy] <;> ring
  have g := a_rule_that_is_the_same_at_every_place_does_to_a_moved_number_what_it_does_to_the_number
    R hA x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : movedBy x (hopBack 0 ⟨0, 0, 0⟩) = hopBack 0 x := by
      ext <;> simp only [movedBy, hopBack] <;> ring
    have t := g (hopBack 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t
  · have e : movedBy x (hopOn 0 ⟨0, 0, 0⟩) = hopOn 0 x := by
      ext <;> simp only [movedBy, hopOn] <;> ring
    have t := g (hopOn 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t
  · have e : movedBy x (hopBack 1 ⟨0, 0, 0⟩) = hopBack 1 x := by
      ext <;> simp only [movedBy, hopBack] <;> ring
    have t := g (hopBack 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t
  · have e : movedBy x (hopOn 1 ⟨0, 0, 0⟩) = hopOn 1 x := by
      ext <;> simp only [movedBy, hopOn] <;> ring
    have t := g (hopOn 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t
  · have e : movedBy x (hopBack 2 ⟨0, 0, 0⟩) = hopBack 2 x := by
      ext <;> simp only [movedBy, hopBack] <;> ring
    have t := g (hopBack 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t
  · have e : movedBy x (hopOn 2 ⟨0, 0, 0⟩) = hopOn 2 x := by
      ext <;> simp only [movedBy, hopOn] <;> ring
    have t := g (hopOn 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
    rw [e, hx] at t
    exact t

theorem the_numbers_at_the_six_neighbours_set_one_at_a_time_and_added_agree_with_the_pattern_at_each_neighbour
    (Q : V3 → NumK K) (x : V3) :
    (Q (hopBack 0 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 0 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 0 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 0 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 0 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 0 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 0 x))))
      ∧ (Q (hopOn 0 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 0 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 0 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 0 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 0 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 0 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 0 x))))
      ∧ (Q (hopBack 1 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 1 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 1 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 1 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 1 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 1 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 1 x))))
      ∧ (Q (hopOn 1 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 1 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 1 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 1 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 1 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 1 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 1 x))))
      ∧ (Q (hopBack 2 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 2 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 2 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 2 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 2 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 2 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 2 x))))
      ∧ (Q (hopOn 2 x) = plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 2 x)) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 2 x)))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 2 x)) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 2 x))))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 2 x)) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 2 x)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 0 x) = Q (hopBack 0 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopBack 0 x) (Q (hopBack 0 x))).1
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopBack 0 x) (Q (hopOn 0 x))).2 (by
        show ¬(x.x - 1 = x.x + 1 ∧ x.y = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopBack 0 x) (Q (hopBack 1 x))).2 (by
        show ¬(x.x - 1 = x.x ∧ x.y = x.y - 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopBack 0 x) (Q (hopOn 1 x))).2 (by
        show ¬(x.x - 1 = x.x ∧ x.y = x.y + 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopBack 0 x) (Q (hopBack 2 x))).2 (by
        show ¬(x.x - 1 = x.x ∧ x.y = x.y ∧ x.z = x.z - 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopBack 0 x) (Q (hopOn 2 x))).2 (by
        show ¬(x.x - 1 = x.x ∧ x.y = x.y ∧ x.z = x.z + 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopOn 0 x) (Q (hopBack 0 x))).2 (by
        show ¬(x.x + 1 = x.x - 1 ∧ x.y = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 0 x) = Q (hopOn 0 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopOn 0 x) (Q (hopOn 0 x))).1
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopOn 0 x) (Q (hopBack 1 x))).2 (by
        show ¬(x.x + 1 = x.x ∧ x.y = x.y - 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopOn 0 x) (Q (hopOn 1 x))).2 (by
        show ¬(x.x + 1 = x.x ∧ x.y = x.y + 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopOn 0 x) (Q (hopBack 2 x))).2 (by
        show ¬(x.x + 1 = x.x ∧ x.y = x.y ∧ x.z = x.z - 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 0 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopOn 0 x) (Q (hopOn 2 x))).2 (by
        show ¬(x.x + 1 = x.x ∧ x.y = x.y ∧ x.z = x.z + 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopBack 1 x) (Q (hopBack 0 x))).2 (by
        show ¬(x.x = x.x - 1 ∧ x.y - 1 = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopBack 1 x) (Q (hopOn 0 x))).2 (by
        show ¬(x.x = x.x + 1 ∧ x.y - 1 = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 1 x) = Q (hopBack 1 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopBack 1 x) (Q (hopBack 1 x))).1
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopBack 1 x) (Q (hopOn 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y - 1 = x.y + 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopBack 1 x) (Q (hopBack 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y - 1 = x.y ∧ x.z = x.z - 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopBack 1 x) (Q (hopOn 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y - 1 = x.y ∧ x.z = x.z + 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopOn 1 x) (Q (hopBack 0 x))).2 (by
        show ¬(x.x = x.x - 1 ∧ x.y + 1 = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopOn 1 x) (Q (hopOn 0 x))).2 (by
        show ¬(x.x = x.x + 1 ∧ x.y + 1 = x.y ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopOn 1 x) (Q (hopBack 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y + 1 = x.y - 1 ∧ x.z = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 1 x) = Q (hopOn 1 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopOn 1 x) (Q (hopOn 1 x))).1
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopOn 1 x) (Q (hopBack 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y + 1 = x.y ∧ x.z = x.z - 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 1 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopOn 1 x) (Q (hopOn 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y + 1 = x.y ∧ x.z = x.z + 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopBack 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopBack 2 x) (Q (hopBack 0 x))).2 (by
        show ¬(x.x = x.x - 1 ∧ x.y = x.y ∧ x.z - 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopBack 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopBack 2 x) (Q (hopOn 0 x))).2 (by
        show ¬(x.x = x.x + 1 ∧ x.y = x.y ∧ x.z - 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopBack 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopBack 2 x) (Q (hopBack 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y - 1 ∧ x.z - 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopBack 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopBack 2 x) (Q (hopOn 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y + 1 ∧ x.z - 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopBack 2 x) = Q (hopBack 2 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopBack 2 x) (Q (hopBack 2 x))).1
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopBack 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopBack 2 x) (Q (hopOn 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y ∧ x.z - 1 = x.z + 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring
  ·
    have e0 : onlyAt (hopBack 0 x) (Q (hopBack 0 x)) (hopOn 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 0 x) (hopOn 2 x) (Q (hopBack 0 x))).2 (by
        show ¬(x.x = x.x - 1 ∧ x.y = x.y ∧ x.z + 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e1 : onlyAt (hopOn 0 x) (Q (hopOn 0 x)) (hopOn 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 0 x) (hopOn 2 x) (Q (hopOn 0 x))).2 (by
        show ¬(x.x = x.x + 1 ∧ x.y = x.y ∧ x.z + 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e2 : onlyAt (hopBack 1 x) (Q (hopBack 1 x)) (hopOn 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 1 x) (hopOn 2 x) (Q (hopBack 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y - 1 ∧ x.z + 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e3 : onlyAt (hopOn 1 x) (Q (hopOn 1 x)) (hopOn 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 1 x) (hopOn 2 x) (Q (hopOn 1 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y + 1 ∧ x.z + 1 = x.z)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e4 : onlyAt (hopBack 2 x) (Q (hopBack 2 x)) (hopOn 2 x) = ⟨0, 0, 0, 0⟩ :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopBack 2 x) (hopOn 2 x) (Q (hopBack 2 x))).2 (by
        show ¬(x.x = x.x ∧ x.y = x.y ∧ x.z + 1 = x.z - 1)
        intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega)
    have e5 : onlyAt (hopOn 2 x) (Q (hopOn 2 x)) (hopOn 2 x) = Q (hopOn 2 x) :=
      (a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere (hopOn 2 x) (hopOn 2 x) (Q (hopOn 2 x))).1
    rw [e0, e1, e2, e3, e4, e5]
    ext <;> simp only [plusK] <;> ring

theorem a_rule_that_adds_and_reaches_only_neighbours_is_the_sum_of_what_it_does_to_each_neighbour
    (R : (V3 → NumK K) → V3 → NumK K)
    (hadd : ∀ (Q Q' : V3 → NumK K) (x : V3),
      R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    (hB : ReachesOnlyNeighbours R) (Q : V3 → NumK K) (x : V3) :
    R Q x = plusK
      (plusK
        (plusK (R (onlyAt (hopBack 0 x) (Q (hopBack 0 x))) x) (R (onlyAt (hopOn 0 x) (Q (hopOn 0 x))) x))
        (plusK (R (onlyAt (hopBack 1 x) (Q (hopBack 1 x))) x) (R (onlyAt (hopOn 1 x) (Q (hopOn 1 x))) x)))
      (plusK (R (onlyAt (hopBack 2 x) (Q (hopBack 2 x))) x) (R (onlyAt (hopOn 2 x) (Q (hopOn 2 x))) x)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ :=
    the_numbers_at_the_six_neighbours_set_one_at_a_time_and_added_agree_with_the_pattern_at_each_neighbour Q x
  have hS : R Q x = R (fun y => plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y)))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) y) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) y))) x := by
    apply hB
    intro a
    rcases a with _ | _ | a
    · exact ⟨a0, a1⟩
    · exact ⟨a2, a3⟩
    · exact ⟨a4, a5⟩
  have s1 : R (fun y => plusK
      (plusK
        (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y))
        (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y)))
      (plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) y) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) y))) x
      = plusK (R (fun y => plusK (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y)) (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y))) x)
        (R (fun y => plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) y) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) y)) x) := hadd _ _ x
  have s2 : R (fun y => plusK (plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y)) (plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y))) x
      = plusK (R (fun y => plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y)) x)
        (R (fun y => plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y)) x) := hadd _ _ x
  have s3 : R (fun y => plusK (onlyAt (hopBack 2 x) (Q (hopBack 2 x)) y) (onlyAt (hopOn 2 x) (Q (hopOn 2 x)) y)) x
      = plusK (R (onlyAt (hopBack 2 x) (Q (hopBack 2 x))) x) (R (onlyAt (hopOn 2 x) (Q (hopOn 2 x))) x) := hadd _ _ x
  have s4 : R (fun y => plusK (onlyAt (hopBack 0 x) (Q (hopBack 0 x)) y) (onlyAt (hopOn 0 x) (Q (hopOn 0 x)) y)) x
      = plusK (R (onlyAt (hopBack 0 x) (Q (hopBack 0 x))) x) (R (onlyAt (hopOn 0 x) (Q (hopOn 0 x))) x) := hadd _ _ x
  have s5 : R (fun y => plusK (onlyAt (hopBack 1 x) (Q (hopBack 1 x)) y) (onlyAt (hopOn 1 x) (Q (hopOn 1 x)) y)) x
      = plusK (R (onlyAt (hopBack 1 x) (Q (hopBack 1 x))) x) (R (onlyAt (hopOn 1 x) (Q (hopOn 1 x))) x) := hadd _ _ x
  rw [hS, s1, s2, s3, s4, s5]

theorem what_a_rule_that_adds_does_to_a_number_at_one_place_adds
    (R : (V3 → NumK K) → V3 → NumK K) (hadd : AddsOnPatterns R) (n m : V3) :
    AddsOnNumbers (fun q => R (onlyAt n q) m) := by
  obtain ⟨h1, h2, h3⟩ := hadd
  refine ⟨fun p q => ?_, fun t q => ?_, fun q => ?_⟩
  · show R (onlyAt n (plusK p q)) m = plusK (R (onlyAt n p) m) (R (onlyAt n q) m)
    rw [(a_pattern_with_a_number_at_one_place_goes_with_sums_multiples_and_the_quarter_turn n p q 0).1]
    exact h1 (onlyAt n p) (onlyAt n q) m
  · show R (onlyAt n (scaleK t q)) m = scaleK t (R (onlyAt n q) m)
    rw [(a_pattern_with_a_number_at_one_place_goes_with_sums_multiples_and_the_quarter_turn n q q t).2.1]
    exact h2 t (onlyAt n q) m
  · show R (onlyAt n (quarterTurnK q)) m = quarterTurnK (R (onlyAt n q) m)
    rw [(a_pattern_with_a_number_at_one_place_goes_with_sums_multiples_and_the_quarter_turn n q q 0).2.2]
    exact h3 (onlyAt n q) m

theorem twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces
    (R : (V3 → NumK K) → V3 → NumK K) (hadd : AddsOnPatterns R) (hA : SameAtEveryPlace R)
    (hB : ReachesOnlyNeighbours R) (Q : V3 → NumK K) (x : V3) :
    plusK (R Q x) (R Q x) = sixPieces (piecesOf R) Q x := by
  have dec := a_rule_that_adds_and_reaches_only_neighbours_is_the_sum_of_what_it_does_to_each_neighbour
    R hadd.1 hB Q x
  have same := fun q : NumK K =>
    a_rule_that_is_the_same_at_every_place_does_at_every_place_what_it_does_at_the_first R hA x q
  have k0 : plusK (R (onlyAt (hopBack 0 x) (Q (hopBack 0 x))) x) (R (onlyAt (hopBack 0 x) (Q (hopBack 0 x))) x)
      = pact (piecesOf R 0 true) (Q (hopBack 0 x)) := by
    rw [(same (Q (hopBack 0 x))).1]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopBack 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopBack 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopBack 0 x))
  have k1 : plusK (R (onlyAt (hopOn 0 x) (Q (hopOn 0 x))) x) (R (onlyAt (hopOn 0 x) (Q (hopOn 0 x))) x)
      = pact (piecesOf R 0 false) (Q (hopOn 0 x)) := by
    rw [(same (Q (hopOn 0 x))).2.1]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopOn 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopOn 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopOn 0 x))
  have k2 : plusK (R (onlyAt (hopBack 1 x) (Q (hopBack 1 x))) x) (R (onlyAt (hopBack 1 x) (Q (hopBack 1 x))) x)
      = pact (piecesOf R 1 true) (Q (hopBack 1 x)) := by
    rw [(same (Q (hopBack 1 x))).2.2.1]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopBack 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopBack 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopBack 1 x))
  have k3 : plusK (R (onlyAt (hopOn 1 x) (Q (hopOn 1 x))) x) (R (onlyAt (hopOn 1 x) (Q (hopOn 1 x))) x)
      = pact (piecesOf R 1 false) (Q (hopOn 1 x)) := by
    rw [(same (Q (hopOn 1 x))).2.2.2.1]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopOn 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopOn 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopOn 1 x))
  have k4 : plusK (R (onlyAt (hopBack 2 x) (Q (hopBack 2 x))) x) (R (onlyAt (hopBack 2 x) (Q (hopBack 2 x))) x)
      = pact (piecesOf R 2 true) (Q (hopBack 2 x)) := by
    rw [(same (Q (hopBack 2 x))).2.2.2.2.1]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopBack 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopBack 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopBack 2 x))
  have k5 : plusK (R (onlyAt (hopOn 2 x) (Q (hopOn 2 x))) x) (R (onlyAt (hopOn 2 x) (Q (hopOn 2 x))) x)
      = pact (piecesOf R 2 false) (Q (hopOn 2 x)) := by
    rw [(same (Q (hopOn 2 x))).2.2.2.2.2]
    exact twice_a_map_of_numbers_that_adds_and_goes_with_the_quarter_turn_is_a_piece
      (fun q => R (onlyAt (hopOn 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩)
      (what_a_rule_that_adds_does_to_a_number_at_one_place_adds R hadd (hopOn 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)
      (Q (hopOn 2 x))
  simp only [sixPieces]
  rw [← k0, ← k1, ← k2, ← k3, ← k4, ← k5, dec]
  ext <;> simp only [plusK] <;> ring

theorem a_piece_times_a_number_acts_as_the_piece_times_the_number
    (t : K) (P : PieceK K) (q : NumK K) : pact (pieceTimes t P) q = scaleK t (pact P q) := by
  ext <;> simp only [pact, pieceTimes, plusK, scaleK, qmulK] <;> ring

theorem where_a_half_is_at_hand_such_a_rule_is_a_step_of_six_pieces
    (R : (V3 → NumK K) → V3 → NumK K) (hadd : AddsOnPatterns R) (hA : SameAtEveryPlace R)
    (hB : ReachesOnlyNeighbours R) (half : K) (hhalf : 2 * half = 1) (Q : V3 → NumK K) (x : V3) :
    R Q x = sixPieces (fun a s => pieceTimes half (piecesOf R a s)) Q x := by
  have h7 :=
    twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces
      R hadd hA hB Q x
  have hs : sixPieces (fun a s => pieceTimes half (piecesOf R a s)) Q x
      = scaleK half (sixPieces (piecesOf R) Q x) := by
    simp only [sixPieces, a_piece_times_a_number_acts_as_the_piece_times_the_number]
    ext <;> simp only [plusK, scaleK] <;> ring
  rw [hs, ← h7]
  ext
  · simp only [plusK, scaleK]
    linear_combination (-(R Q x).r) * hhalf
  · simp only [plusK, scaleK]
    linear_combination (-(R Q x).x) * hhalf
  · simp only [plusK, scaleK]
    linear_combination (-(R Q x).y) * hhalf
  · simp only [plusK, scaleK]
    linear_combination (-(R Q x).z) * hhalf

theorem a_step_of_six_pieces_adds_is_the_same_at_every_place_and_reaches_only_neighbours
    (P : ℕ → Bool → PieceK K) :
    AddsOnPatterns (sixPieces P) ∧ SameAtEveryPlace (sixPieces P)
      ∧ ReachesOnlyNeighbours (sixPieces P) := by
  have m1 := fun (A : PieceK K) =>
    (a_piece_adds_takes_multiples_through_and_goes_with_the_quarter_turn A).1
  have m2 := fun (A : PieceK K) =>
    (a_piece_adds_takes_multiples_through_and_goes_with_the_quarter_turn A).2.1
  have m3 := fun (A : PieceK K) =>
    (a_piece_adds_takes_multiples_through_and_goes_with_the_quarter_turn A).2.2
  refine ⟨⟨fun Q Q' x => ?_, fun t Q x => ?_, fun Q x => ?_⟩, fun d Q x => ?_, fun Q Q' x h => ?_⟩
  · simp only [sixPieces, m1]
    ext <;> simp only [plusK] <;> ring
  · simp only [sixPieces, m2]
    ext <;> simp only [plusK, scaleK] <;> ring
  · simp only [sixPieces, m3]
    ext <;> simp only [plusK, quarterTurnK, qmulK] <;> ring
  · obtain ⟨h0b, h0o, h1b, h1o, h2b, h2o⟩ := a_hop_goes_past_a_move_of_the_places d x
    simp only [sixPieces, h0b, h0o, h1b, h1o, h2b, h2o]
  · simp only [sixPieces]
    rw [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

theorem a_record_of_the_rule_on_file_is_a_step_of_six_pieces_with_four_of_them_nothing
    (Q : V3 → NumK K) (x : V3) :
    recordK 0 Q x = sixPieces (fun b s => match b with
        | 0 => halfPiece 0 s
        | _ => pzero) Q x
      ∧ recordK 1 Q x = sixPieces (fun b s => match b with
        | 1 => halfPiece 1 s
        | _ => pzero) Q x
      ∧ recordK 2 Q x = sixPieces (fun b s => match b with
        | 2 => halfPiece 2 s
        | _ => pzero) Q x := by
  have z : ∀ q : NumK K, pact pzero q = ⟨0, 0, 0, 0⟩ := by
    intro q
    ext <;> simp only [pact, pzero, plusK, qmulK] <;> ring
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [a_record_is_two_pieces]
     simp only [sixPieces, z]
     ext <;> simp only [plusK] <;> ring)

theorem with_whole_parts_a_rule_that_adds_takes_whole_multiples_through
    (R : (V3 → NumK ℤ) → V3 → NumK ℤ)
    (hadd : ∀ (Q Q' : V3 → NumK ℤ) (x : V3),
      R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    (t : ℤ) (Q : V3 → NumK ℤ) (x : V3) :
    R (fun y => scaleK t (Q y)) x = scaleK t (R Q x) := by
  refine Int.induction_on (motive := fun t => R (fun y => scaleK t (Q y)) x = scaleK t (R Q x))
    t ?_ ?_ ?_
  · have e : (fun y => scaleK (0 : ℤ) (Q y))
        = fun y => plusK (scaleK (0 : ℤ) (Q y)) (scaleK (0 : ℤ) (Q y)) := by
      funext y
      ext <;> simp only [plusK, scaleK] <;> ring
    have h : R (fun y => scaleK (0 : ℤ) (Q y)) x
        = plusK (R (fun y => scaleK (0 : ℤ) (Q y)) x) (R (fun y => scaleK (0 : ℤ) (Q y)) x) :=
      (congrArg (fun F => R F x) e).trans (hadd _ _ x)
    have hr := congrArg NumK.r h
    have hx := congrArg NumK.x h
    have hy := congrArg NumK.y h
    have hz := congrArg NumK.z h
    simp only [plusK, scaleK] at hr hx hy hz
    show R (fun y => scaleK (0 : ℤ) (Q y)) x = scaleK (0 : ℤ) (R Q x)
    ext
    · simp only [scaleK]
      omega
    · simp only [scaleK]
      omega
    · simp only [scaleK]
      omega
    · simp only [scaleK]
      omega
  · intro i ih
    have e : (fun y => scaleK ((i : ℤ) + 1) (Q y))
        = fun y => plusK (scaleK (i : ℤ) (Q y)) (Q y) := by
      funext y
      ext <;> simp only [plusK, scaleK] <;> ring
    have h : R (fun y => scaleK ((i : ℤ) + 1) (Q y)) x
        = plusK (R (fun y => scaleK (i : ℤ) (Q y)) x) (R Q x) :=
      (congrArg (fun F => R F x) e).trans (hadd _ Q x)
    show R (fun y => scaleK ((i : ℤ) + 1) (Q y)) x = scaleK ((i : ℤ) + 1) (R Q x)
    rw [h, ih]
    ext <;> simp only [plusK, scaleK] <;> ring
  · intro i ih
    have e : (fun y => scaleK (-(i : ℤ)) (Q y))
        = fun y => plusK (scaleK (-(i : ℤ) - 1) (Q y)) (Q y) := by
      funext y
      ext <;> simp only [plusK, scaleK] <;> ring
    have h : R (fun y => scaleK (-(i : ℤ)) (Q y)) x
        = plusK (R (fun y => scaleK (-(i : ℤ) - 1) (Q y)) x) (R Q x) :=
      (congrArg (fun F => R F x) e).trans (hadd _ Q x)
    have ih' : R (fun y => scaleK (-(i : ℤ)) (Q y)) x = scaleK (-(i : ℤ)) (R Q x) := ih
    rw [ih'] at h
    have hr := congrArg NumK.r h
    have hx := congrArg NumK.x h
    have hy := congrArg NumK.y h
    have hz := congrArg NumK.z h
    simp only [plusK, scaleK] at hr hx hy hz
    show R (fun y => scaleK (-(i : ℤ) - 1) (Q y)) x = scaleK (-(i : ℤ) - 1) (R Q x)
    ext
    · simp only [scaleK]
      linear_combination (-1 : ℤ) * hr
    · simp only [scaleK]
      linear_combination (-1 : ℤ) * hx
    · simp only [scaleK]
      linear_combination (-1 : ℤ) * hy
    · simp only [scaleK]
      linear_combination (-1 : ℤ) * hz

theorem with_whole_parts_the_theorem_needs_adding_and_the_quarter_turn_only
    (R : (V3 → NumK ℤ) → V3 → NumK ℤ)
    (hadd : ∀ (Q Q' : V3 → NumK ℤ) (x : V3),
      R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    (hturn : ∀ (Q : V3 → NumK ℤ) (x : V3),
      R (fun y => quarterTurnK (Q y)) x = quarterTurnK (R Q x))
    (hA : SameAtEveryPlace R) (hB : ReachesOnlyNeighbours R) (Q : V3 → NumK ℤ) (x : V3) :
    plusK (R Q x) (R Q x) = sixPieces (piecesOf R) Q x :=
  twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces
    R ⟨hadd, fun t Q x => with_whole_parts_a_rule_that_adds_takes_whole_multiples_through R hadd t Q x,
      hturn⟩ hA hB Q x

theorem without_the_quarter_turn_a_map_that_adds_need_not_be_a_piece :
    (∀ p q : NumK ℤ, qmulK (plusK p q) ⟨0, 0, 1, 0⟩
        = plusK (qmulK p ⟨0, 0, 1, 0⟩) (qmulK q ⟨0, 0, 1, 0⟩))
      ∧ (∀ (t : ℤ) (q : NumK ℤ), qmulK (scaleK t q) ⟨0, 0, 1, 0⟩
        = scaleK t (qmulK q ⟨0, 0, 1, 0⟩))
      ∧ ¬∃ P : PieceK ℤ, ∀ q : NumK ℤ,
          plusK (qmulK q ⟨0, 0, 1, 0⟩) (qmulK q ⟨0, 0, 1, 0⟩) = pact P q := by
  refine ⟨fun p q => ?_, fun t q => ?_, ?_⟩
  · ext <;> simp only [plusK, qmulK] <;> ring
  · ext <;> simp only [scaleK, qmulK] <;> ring
  · intro hex
    obtain ⟨P, h⟩ := hex
    have h1 := congrArg NumK.y (h ⟨1, 0, 0, 0⟩)
    have h2 := congrArg NumK.z (h ⟨0, 1, 0, 0⟩)
    simp only [pact, plusK, qmulK] at h1 h2
    omega

end APFPaper6.TurnRuleK
