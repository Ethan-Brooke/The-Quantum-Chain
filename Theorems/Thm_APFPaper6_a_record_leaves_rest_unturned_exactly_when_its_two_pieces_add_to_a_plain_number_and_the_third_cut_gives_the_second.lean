/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_record_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number_and_the_third_cut_gives_the_second
title: Two pieces that do the same to every number are one piece; a step along one axis leaves rest unturned exactly when its two pieces add to a plain number; so the ruling on rest, with the scale, gives the line on rest of the second cut; a world that meets the third cut of the charter meets the second and the published conditions; and the rule on file leaves rest unturned and meets the third cut
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-21 12:10 HST: "yes", to this seat's call "where nothing is held and
 the number is the same at every place, does a record leave it unturned?" (this seat's record).
 Def_APFPaper6_ARuleThatLeavesRestUnturnedAndTheThirdCutOfTheCharter (this pass); the theorem files of
 passes 167, 168 and 170.
consumes_inputs: none.
standing: PROVED, with parts in any commutative ring; where a theorem asks that what gives nothing when
 doubled is nothing, it says so. Nothing here is derived from the declared inputs. That "unturned" is
 "given back times a plain number" is this seat's reading of the ruling, NOT RULED.
statement:
 (the_piece_read_off_what_a_piece_does_is_twice_the_piece).
 (where_halving_is_safe_pieces_that_do_the_same_to_every_number_are_one_piece) a piece is fixed by what
 it does.
 (a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number) where
 halving is safe, for any axis and any two pieces.
 (the_ruling_on_rest_and_the_scale_give_the_line_on_rest) if such a step leaves rest unturned and the
 first part of the near side of P + M is two, then P + M is the plain number two.
 (a_world_that_meets_the_third_cut_of_the_charter_meets_the_second),
 (every_world_that_meets_the_third_cut_of_the_charter_meets_the_published_conditions).
 (a_record_of_the_rule_on_file_leaves_rest_unturned) for a record along any axis, with the plain
 number two.
 (three_records_of_the_rule_on_file_in_a_row_leave_rest_unturned) with the plain number eight.
 (the_rule_on_file_meets_the_third_cut_of_the_charter) where halving is safe.
not_claimed: any other line of the third cut; that "unturned" is rightly read; anything about places that
 hold; the published theorem that nothing else meets their conditions; anything from the inputs.
-/
import Definitions.Def_APFPaper6_ARuleThatLeavesRestUnturnedAndTheThirdCutOfTheCharter
import Theorems.Thm_APFPaper6_a_world_that_meets_the_second_cut_of_the_charter_meets_the_first_and_the_published_conditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem the_piece_read_off_what_a_piece_does_is_twice_the_piece (P : PieceK K) :
    pieceOf (pact P) = padd P P := by
  ext <;> simp only [pieceOf, pact, padd, plusK, minusK, negK, qmulK] <;> ring

theorem where_halving_is_safe_pieces_that_do_the_same_to_every_number_are_one_piece
    (hK : ∀ t : K, t + t = 0 → t = 0) (P P' : PieceK K) (h : ∀ q : NumK K, pact P q = pact P' q) :
    P = P' := by
  have e : pact P = pact P' := funext h
  have t : padd P P = padd P' P' := by
    rw [← the_piece_read_off_what_a_piece_does_is_twice_the_piece P,
      ← the_piece_read_off_what_a_piece_does_is_twice_the_piece P', e]
  have key : ∀ u v : K, u + u = v + v → u = v := fun u v huv => by
    have z := hK (u - v) (by linear_combination huv)
    linear_combination z
  exact PieceK.ext
    (NumK.ext (key _ _ (congrArg (fun A : PieceK K => A.near.r) t))
      (key _ _ (congrArg (fun A : PieceK K => A.near.x) t))
      (key _ _ (congrArg (fun A : PieceK K => A.near.y) t))
      (key _ _ (congrArg (fun A : PieceK K => A.near.z) t)))
    (NumK.ext (key _ _ (congrArg (fun A : PieceK K => A.far.r) t))
      (key _ _ (congrArg (fun A : PieceK K => A.far.x) t))
      (key _ _ (congrArg (fun A : PieceK K => A.far.y) t))
      (key _ _ (congrArg (fun A : PieceK K => A.far.z) t)))

theorem a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number
    (hK : ∀ t : K, t + t = 0 → t = 0) (a : ℕ) (P M : PieceK K) :
    LeavesRestUnturned (oneAxisStep a P M) ↔ ∃ m : K, padd P M = pscal m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, where_halving_is_safe_pieces_that_do_the_same_to_every_number_are_one_piece hK
      (padd P M) (pscal m) fun q => ?_⟩
    have s : plusK (pact P q) (pact M q) = scaleK m q := hm q ⟨0, 0, 0⟩
    rw [(what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number P M m q).1, s]
    exact (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number P M m q).2.2.symm
  · intro h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun q x => ?_⟩
    show plusK (pact P q) (pact M q) = scaleK m q
    rw [← (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number P M m q).1, hm]
    exact (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number P M m q).2.2

theorem the_ruling_on_rest_and_the_scale_give_the_line_on_rest
    (hK : ∀ t : K, t + t = 0 → t = 0) (a : ℕ) (P M : PieceK K)
    (h : LeavesRestUnturned (oneAxisStep a P M)) (hs : (padd P M).near.r = 2) :
    padd P M = pscal 2 := by
  obtain ⟨m, hm⟩ :=
    (a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number
      hK a P M).mp h
  have e : (padd P M).near.r = m := congrArg (fun A : PieceK K => A.near.r) hm
  have hm2 : m = 2 := by rw [← e, hs]
  rw [hm, hm2]

theorem a_world_that_meets_the_third_cut_of_the_charter_meets_the_second
    (W : RecordWorld K) (h : CharterThirdCut W) : CharterSecondCut W := by
  have hK := h.supplied_what_gives_nothing_when_doubled_is_nothing
  obtain ⟨r1, r2, r3⟩ := h.ruled_2026_11_21_1210_at_rest_a_record_leaves_the_number_unturned
  obtain ⟨s1, s2, s3⟩ := h.supplied_the_scale_of_each_record_is_two
  exact ⟨hK, h.published_each_record_can_be_undone,
    ⟨the_ruling_on_rest_and_the_scale_give_the_line_on_rest hK 0 W.fwd1 W.bck1 r1 s1,
      the_ruling_on_rest_and_the_scale_give_the_line_on_rest hK 1 W.fwd2 W.bck2 r2 s2,
      the_ruling_on_rest_and_the_scale_give_the_line_on_rest hK 2 W.fwd3 W.bck3 r3 s3⟩,
    h.supplied_each_record_splits,
    h.ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis,
    h.supplied_the_step_is_the_three_records_in_a_row⟩

theorem every_world_that_meets_the_third_cut_of_the_charter_meets_the_published_conditions
    (W : RecordWorld K) (h : CharterThirdCut W) : MeetsThePublishedConditions (asStepWorld W) :=
  every_world_that_meets_the_second_cut_of_the_charter_meets_the_published_conditions W
    (a_world_that_meets_the_third_cut_of_the_charter_meets_the_second W h)

theorem a_record_of_the_rule_on_file_leaves_rest_unturned (a : ℕ) :
    LeavesRestUnturned (recordK (K := K) a) := by
  refine ⟨2, fun q x => ?_⟩
  ext <;> simp only [recordK, plusK, minusK, scaleK] <;> ring

theorem three_records_of_the_rule_on_file_in_a_row_leave_rest_unturned :
    LeavesRestUnturned (runK (K := K) [0, 1, 2]) := by
  have r : ∀ (a : ℕ) (q : NumK K), recordK a (fun _ => q) = fun _ => scaleK 2 q := fun a q => by
    funext x
    ext <;> simp only [recordK, plusK, minusK, scaleK] <;> ring
  refine ⟨8, fun q x => ?_⟩
  show recordK 2 (recordK 1 (recordK 0 (fun _ => q))) x = scaleK 8 q
  rw [r 0, r 1, r 2]
  show scaleK 2 (scaleK 2 (scaleK 2 q)) = scaleK 8 q
  ext <;> simp only [scaleK] <;> ring

theorem the_rule_on_file_meets_the_third_cut_of_the_charter
    (hK : ∀ t : K, t + t = 0 → t = 0) : CharterThirdCut (recordWorldOnFile (K := K)) := by
  have s := the_rule_on_file_meets_the_second_cut_of_the_charter hK
  obtain ⟨b1, b2, b3⟩ := s.condition_each_record_only_doubles_at_rest
  refine ⟨hK, s.published_each_record_can_be_undone, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    s.supplied_each_record_splits,
    s.ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis,
    s.supplied_the_step_is_the_three_records_in_a_row⟩
  · exact (a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number
      hK 0 _ _).mpr ⟨2, b1⟩
  · exact (a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number
      hK 1 _ _).mpr ⟨2, b2⟩
  · exact (a_step_along_one_axis_leaves_rest_unturned_exactly_when_its_two_pieces_add_to_a_plain_number
      hK 2 _ _).mpr ⟨2, b3⟩
  · exact congrArg (fun A : PieceK K => A.near.r) b1
  · exact congrArg (fun A : PieceK K => A.near.r) b2
  · exact congrArg (fun A : PieceK K => A.near.r) b3

end APFPaper6.TurnRuleK
