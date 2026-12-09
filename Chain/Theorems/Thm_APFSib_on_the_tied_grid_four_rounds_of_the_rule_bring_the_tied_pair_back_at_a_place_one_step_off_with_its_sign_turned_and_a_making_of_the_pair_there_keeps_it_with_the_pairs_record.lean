/-
APFSib.PairKeeperThm. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 20:20 Pacific, "register then keepers question".

The keeper's question: after the rule has carried the tied pair apart, does anything bring it back wholly to a
place on its side? What is here, on the tied grid of Paper 6, for the tied pair at the place nought and the
rounds along axes 1, 2, 0 and 1. A round is a record of the rule for the first way and then one for the second.

1. A MAKING OF THE PAIR IS A KEEPER'S ACT. Wherever a side of the mark of the pair is open, a making of the mark
   of the pair on that side leaves the pair wholly there on that side.
2. THE RULE BRINGS THE TIE BACK. After four rounds, at the place (1, 0, 1), the joint is the antisymmetric joint
   again, twice over and with its sign turned.
3. So the side opposed of the mark of the pair is open there again, and the side alike is not.
4. THE KEEPER. A making of the mark of the pair there leaves the pair wholly at that place on the side opposed,
   with neither way on a side: the tied pair again.
5. The part kept has size 8.

With this seat's file of 19:52: a making of the mark of the pair keeps the pair's record and no way's, and a
record of the rule keeps none.

What is not here: the word of the tied grid is not assembled; these are its fragments' acts on the field. Other
starts, other places and other axes are not run. That the pair can be kept at the place it was is not shown.
Nothing here is said of any declared form of the inputs. The tied grid is a supplied world.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_the_tied_grid_the_rule_that_strains_the_tied_pair_keeps_its_weight_up_to_its_own_doubling_and_its_two_parts_alike_in_size_so_what_no_record_holds_there_is_the_carried_weight

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne.Seeker APFSib.PairTaut

namespace APFSib.PairKeeperThm

local notation "fourRounds" =>
  (TwoWaysGrid.tickSecond 1 (TwoWaysGrid.tickFirst 1 (TwoWaysGrid.tickSecond 0 (TwoWaysGrid.tickFirst 0
    (TwoWaysGrid.tickSecond 2 (TwoWaysGrid.tickFirst 2 (TwoWaysGrid.tickSecond 1 (TwoWaysGrid.tickFirst 1
      (TwoWaysGrid.tiedAt (⟨0, 0, 0⟩ : V3))))))))))

local notation "oneOff" => (⟨1, 0, 1⟩ : V3)

/-- At its place, what a making of the mark of the pair leaves is the side gained of what was there. -/
theorem what_a_making_of_the_mark_of_the_pair_leaves_at_its_place (p : V3) (u : Bool)
    (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madePairF p u Ψ p p = TwoWaysGrid.gainPair u (Ψ p p) :=
  if_pos ⟨rfl, rfl⟩

/-- A MAKING OF THE PAIR IS A KEEPER'S ACT. Wherever a side of the mark of the pair is open, a making of the
mark of the pair on that side leaves the pair wholly there on that side. -/
theorem a_making_of_the_mark_of_the_pair_leaves_the_pair_wholly_there_on_its_side (p : V3) (u : Bool)
    (Ψ : TwoWaysGrid.JField) (h : TwoWaysGrid.openPairAt p u Ψ) :
    PairWhollyAt p u (TwoWaysGrid.madePairF p u Ψ) := by
  have e1 := what_a_making_of_the_mark_of_the_pair_leaves_at_its_place p u Ψ
  refine ⟨?_, ?_, ?_⟩
  · show TwoWaysGrid.pairOpen u (TwoWaysGrid.madePairF p u Ψ p p)
    rw [e1]
    show TwoWaysGrid.gainPair u (TwoWaysGrid.gainPair u (Ψ p p)) ≠ TwoWaysGrid.zeroJ
    rw [TwoWaysGrid.a_side_of_the_mark_of_the_pair_gained_again_changes_nothing]
    exact h
  · show ¬ TwoWaysGrid.pairOpen (!u) (TwoWaysGrid.madePairF p u Ψ p p)
    rw [e1]
    exact TwoWaysGrid.after_a_side_of_the_mark_of_the_pair_is_gained_the_other_is_not_open u (Ψ p p)
  · intro q v hq
    have e2 : TwoWaysGrid.madePairF p u Ψ q q = TwoWaysGrid.zeroJ :=
      if_neg (fun c : q = p ∧ q = p => hq c.1)
    show ¬ TwoWaysGrid.pairOpen v (TwoWaysGrid.madePairF p u Ψ q q)
    rw [e2]
    exact APFSib.PairTautThm.nothing_has_no_side_of_the_mark_of_the_pair_open v

/-- THE RULE BRINGS THE TIE BACK. After four rounds along axes 1, 2, 0 and 1, the tied pair of the place nought
has, at the place (1, 0, 1), the antisymmetric joint again, twice over and with its sign turned. -/
theorem after_four_rounds_of_the_rule_the_tied_pair_is_tied_again_at_a_place_one_step_off_with_its_sign_turned :
    fourRounds oneOff oneOff = (⟨0, 0, -2, 0⟩, ⟨2, 0, 0, 0⟩) := by
  have h : (fourRounds oneOff oneOff).1.r = 0 ∧ (fourRounds oneOff oneOff).1.x = 0 ∧
      (fourRounds oneOff oneOff).1.y = -2 ∧ (fourRounds oneOff oneOff).1.z = 0 ∧
      (fourRounds oneOff oneOff).2.r = 2 ∧ (fourRounds oneOff oneOff).2.x = 0 ∧
      (fourRounds oneOff oneOff).2.y = 0 ∧ (fourRounds oneOff oneOff).2.z = 0 := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact Prod.ext (Num4.ext h1 h2 h3 h4) (Num4.ext h5 h6 h7 h8)

/-- After four rounds the side opposed of the mark of the pair is open again at that place, and the side alike
is not. -/
theorem after_four_rounds_of_the_rule_the_side_opposed_of_the_pair_is_open_again_one_step_off :
    TwoWaysGrid.openPairAt oneOff false fourRounds ∧ ¬ TwoWaysGrid.openPairAt oneOff true fourRounds := by
  have e := after_four_rounds_of_the_rule_the_tied_pair_is_tied_again_at_a_place_one_step_off_with_its_sign_turned
  constructor
  · show TwoWaysGrid.pairOpen false (fourRounds oneOff oneOff)
    rw [e]
    exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) (by decide)
  · show ¬ TwoWaysGrid.pairOpen true (fourRounds oneOff oneOff)
    rw [e]
    exact fun h => h rfl

/-- THE KEEPER. After four rounds, a making of the mark of the pair at that place, on the side opposed, leaves
the pair wholly there on that side with neither way on a side, and what is there is the antisymmetric joint
twice over with its sign turned. Its size is 8. -/
theorem after_four_rounds_a_making_of_the_mark_of_the_pair_leaves_the_tied_pair_again :
    PairWhollyAt oneOff false (TwoWaysGrid.madePairF oneOff false fourRounds) ∧
      NeitherWayOnASideAt oneOff (TwoWaysGrid.madePairF oneOff false fourRounds) ∧
      TwoWaysGrid.madePairF oneOff false fourRounds oneOff oneOff = (⟨0, 0, -2, 0⟩, ⟨2, 0, 0, 0⟩) ∧
      RawSelector.size (TwoWaysGrid.madePairF oneOff false fourRounds oneOff oneOff) = 8 := by
  have e := after_four_rounds_of_the_rule_the_tied_pair_is_tied_again_at_a_place_one_step_off_with_its_sign_turned
  have e3 : TwoWaysGrid.madePairF oneOff false fourRounds oneOff oneOff =
      (⟨0, 0, -2, 0⟩, ⟨2, 0, 0, 0⟩) := by
    rw [what_a_making_of_the_mark_of_the_pair_leaves_at_its_place, e]
    rfl
  refine ⟨a_making_of_the_mark_of_the_pair_leaves_the_pair_wholly_there_on_its_side oneOff false _
    after_four_rounds_of_the_rule_the_side_opposed_of_the_pair_is_open_again_one_step_off.1, ?_, e3, ?_⟩
  · intro w s
    cases w
    · refine ⟨oneOff, ?_⟩
      show TwoWays.secondOpen s (TwoWaysGrid.madePairF oneOff false fourRounds oneOff oneOff)
      rw [e3]
      cases s
      · exact Or.inl (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
    · refine ⟨oneOff, ?_⟩
      show TwoWays.firstOpen s (TwoWaysGrid.madePairF oneOff false fourRounds oneOff oneOff)
      rw [e3]
      cases s
      · exact fun h => absurd (congrArg Num4.r h) (by decide)
      · exact fun h => absurd (congrArg Num4.y h) (by decide)
  · rw [e3]
    norm_num [RawSelector.size, RawSelector.square]

end APFSib.PairKeeperThm
