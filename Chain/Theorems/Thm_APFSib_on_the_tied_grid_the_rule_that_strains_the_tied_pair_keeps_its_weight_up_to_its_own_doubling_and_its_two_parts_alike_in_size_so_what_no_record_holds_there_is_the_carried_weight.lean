/-
APFSib.PairCarriedThm. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 19:58 Pacific, "held agaions tthe strain is the carrier? the trace? run it."

What is here, on the tied grid of Paper 6, with the field's mass as row 294 carries it from Seeker's tree:
1. The tied pair is sparse and its weight is 2.
2. THE WEIGHT IS CARRIED. After a record of the rule for each way along one axis, the weight is 8: the
   weight it had, doubled once by each record of the rule. Row 294's tick law does the work.
3. THE TWO PARTS STAY ALIKE IN SIZE. After those two records the field has a part of size 4 with the first
   way ahead and the second behind, and a part of size 4 with the first behind and the second ahead.

With this seat's file of 19:52: the same word keeps no record and leaves no side of the mark of the pair open
at any place. So on the tied pair the rule ends the pair's mark at a place, and the weight goes on with nothing
kept for it.

What is not here: any word that keeps the pair's mark at its place. Nothing here is said of any declared form
of the inputs. The tied grid is a supplied world.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_the_tied_grid_the_tied_pair_holds_the_pairs_side_with_neither_way_on_a_side_the_rule_for_each_way_keeps_no_record_and_leaves_no_side_of_the_pair_open_and_a_ways_making_keeps_it
import Theorems.Thm_APFSeeker_a_word_of_the_one_world_that_ends_with_the_grid_book_blank_leaves_the_fields_mass_a_power_of_two_times_what_it_was_carried_from_Seekers_tree

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne.Seeker

namespace APFSib.PairCarriedThm

/-- The tied pair is sparse: it has something at one pair of places only. -/
theorem the_tied_pair_is_sparse (p0 : V3) : RawSelector.Sparse (TwoWaysGrid.tiedAt p0) := by
  refine (Set.finite_singleton ((p0, p0) : RawSelector.Loc)).subset ?_
  intro z hz
  show z = (p0, p0)
  by_contra hne
  exact hz (if_neg (fun c : z.1 = p0 ∧ z.2 = p0 => hne (Prod.ext c.1 c.2)))

/-- The tied pair's weight is 2. -/
theorem the_tied_pairs_weight_is_two (p0 : V3) : RawSelector.mass (TwoWaysGrid.tiedAt p0) = 2 := by
  have h : ∀ z : RawSelector.Loc, z ≠ (p0, p0) →
      RawSelector.size (TwoWaysGrid.tiedAt p0 z.1 z.2) = 0 := by
    intro z hz
    have e : TwoWaysGrid.tiedAt p0 z.1 z.2 = TwoWaysGrid.zeroJ :=
      if_neg (fun c : z.1 = p0 ∧ z.2 = p0 => hz (Prod.ext c.1 c.2))
    rw [e]
    norm_num [RawSelector.size, RawSelector.square, TwoWaysGrid.zeroJ]
  show (∑ᶠ z : RawSelector.Loc, RawSelector.size (TwoWaysGrid.tiedAt p0 z.1 z.2)) = 2
  rw [finsum_eq_single _ (p0, p0) h]
  show RawSelector.size (TwoWaysGrid.tiedAt p0 p0 p0) = 2
  rw [APFSib.PairTautThm.the_tied_pair_at_its_place]
  norm_num [RawSelector.size, RawSelector.square, TwoWays.singlet]

/-- THE WEIGHT IS CARRIED. A record of the rule for each way doubles the tied pair's weight once each and does
nothing else to it: 2 before, 8 after. -/
theorem a_record_of_the_rule_for_each_way_carries_the_tied_pairs_weight (k : Fin 3) (p0 : V3) :
    RawSelector.mass (TwoWaysGrid.tiedAt p0) = 2 ∧
      RawSelector.mass
        (TwoWaysGrid.tickSecond k (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0))) = 8 := by
  have hs := the_tied_pair_is_sparse p0
  have h0 := the_tied_pairs_weight_is_two p0
  have h1 : RawSelector.mass (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0)) =
      RawSelector.mass (TwoWaysGrid.tiedAt p0) + RawSelector.mass (TwoWaysGrid.tiedAt p0) :=
    RawSelector.tick_mass hs true k
  have h2 : RawSelector.mass
        (TwoWaysGrid.tickSecond k (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0))) =
      RawSelector.mass (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0)) +
        RawSelector.mass (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0)) :=
    RawSelector.tick_mass (RawSelector.sparse_tick hs true k) false k
  refine ⟨h0, ?_⟩
  rw [h2, h1, h0]
  norm_num

/-- THE TWO PARTS STAY ALIKE IN SIZE. After a record of the rule for each way along one axis, the tied pair
has a part of size 4 with the first way ahead and the second behind, and a part of size 4 with the first
behind and the second ahead. -/
theorem after_a_record_of_the_rule_for_each_way_the_tied_pairs_two_parts_are_alike_in_size (k : Fin 3)
    (p0 : V3) :
    RawSelector.size
        (TwoWaysGrid.tickSecond k (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0))
          (MarkGrid.ahead k p0) (MarkGrid.behind k p0)) = 4 ∧
      RawSelector.size
        (TwoWaysGrid.tickSecond k (TwoWaysGrid.tickFirst k (TwoWaysGrid.tiedAt p0))
          (MarkGrid.behind k p0) (MarkGrid.ahead k p0)) = 4 := by
  have hne := TwoWaysGrid.the_place_ahead_is_not_the_place_behind k p0
  constructor
  · rw [TwoWaysGrid.a_tied_pair_after_a_record_of_the_rule_for_each_way, if_pos ⟨rfl, rfl⟩,
      if_neg (fun c : MarkGrid.ahead k p0 = MarkGrid.behind k p0 ∧
        MarkGrid.behind k p0 = MarkGrid.ahead k p0 => hne c.1)]
    norm_num [RawSelector.size, RawSelector.square]
  · rw [TwoWaysGrid.a_tied_pair_after_a_record_of_the_rule_for_each_way,
      if_neg (fun c : MarkGrid.behind k p0 = MarkGrid.ahead k p0 ∧
        MarkGrid.ahead k p0 = MarkGrid.behind k p0 => hne c.1.symm), if_pos ⟨rfl, rfl⟩]
    norm_num [RawSelector.size, RawSelector.square]

end APFSib.PairCarriedThm
