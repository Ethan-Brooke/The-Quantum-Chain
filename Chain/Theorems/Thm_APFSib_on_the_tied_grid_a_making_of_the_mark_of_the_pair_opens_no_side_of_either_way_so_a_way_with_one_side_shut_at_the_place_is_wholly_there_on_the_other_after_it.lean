/-
APF Foundation Ledger — theorem node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_on_the_tied_grid_a_making_of_the_mark_of_the_pair_opens_no_side_of_either_way_so_a_way_with_one_side_shut_at_the_place_is_wholly_there_on_the_other_after_it
title: On the tied grid, a making of the mark of the pair opens no side of either way, so a way with one side shut at the place is wholly there on the other after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 22:01 Pacific ("tee up calls"), call 90 (5e), and his rule of that day:
 "We don't need ruling when math will do."
status: PROVED (standard axioms). On the tied grid of Paper 6, a supplied world, for every field, place and
 side.
statement: (1) After a making of the mark of the pair at a place, a side of a way can be gained only at that place,
 and only if it could be gained there before. (2) If the making can run and a way's other side is shut at the
 place, after it that way is wholly at the place on its side.
note: A making of the pair may shut a side of a way; it never opens one. The word of the tied grid is not
 assembled; these are the acts of its fragments on the field.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

namespace APFSib.PairMakingThm

/-- At its place, what a making of the mark of the pair leaves is the side gained of what was there. -/
theorem what_a_making_of_the_mark_of_the_pair_leaves_at_its_place (p : V3) (u : Bool)
    (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madePairF p u Ψ p p = TwoWaysGrid.gainPair u (Ψ p p) :=
  if_pos ⟨rfl, rfl⟩

/-- Away from its pair of places, a making of the mark of the pair leaves nothing. -/
theorem what_a_making_of_the_mark_of_the_pair_leaves_elsewhere (p p' q : V3) (u : Bool)
    (Ψ : TwoWaysGrid.JField) (h : ¬ (p' = p ∧ q = p)) :
    TwoWaysGrid.madePairF p u Ψ p' q = TwoWaysGrid.zeroJ :=
  if_neg h

/-- Nothing has no side of the first way open. -/
theorem nothing_has_no_side_of_the_first_way_open (s : Bool) :
    ¬ TwoWays.firstOpen s TwoWaysGrid.zeroJ := by
  cases s
  · show ¬ ((⟨0, 0, 0, 0⟩ : Num4) ≠ ⟨0, 0, 0, 0⟩)
    exact fun h => h rfl
  · show ¬ ((⟨0, 0, 0, 0⟩ : Num4) ≠ ⟨0, 0, 0, 0⟩)
    exact fun h => h rfl

/-- Nothing has no side of the second way open. -/
theorem nothing_has_no_side_of_the_second_way_open (s : Bool) :
    ¬ TwoWays.secondOpen s TwoWaysGrid.zeroJ := by
  cases s
  · show ¬ ((((0 : ℤ) ≠ 0) ∨ ((0 : ℤ) ≠ 0)) ∨ (((0 : ℤ) ≠ 0) ∨ ((0 : ℤ) ≠ 0)))
    tauto
  · show ¬ ((((0 : ℤ) ≠ 0) ∨ ((0 : ℤ) ≠ 0)) ∨ (((0 : ℤ) ≠ 0) ∨ ((0 : ℤ) ≠ 0)))
    tauto

/-- A side of the first way that is open after a side of the mark of the pair is gained was open before. -/
theorem a_side_of_the_first_way_open_after_the_pairs_side_is_gained_was_open (s u : Bool)
    (J : TwoWays.Joint2) (h : TwoWays.firstOpen s (TwoWaysGrid.gainPair u J)) :
    TwoWays.firstOpen s J := by
  cases s <;> cases u
  · show J.2 ≠ ⟨0, 0, 0, 0⟩
    intro hz
    apply h
    show (⟨J.2.r, J.2.x, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩
    rw [hz]
  · show J.2 ≠ ⟨0, 0, 0, 0⟩
    intro hz
    apply h
    show (⟨0, 0, J.2.y, J.2.z⟩ : Num4) = ⟨0, 0, 0, 0⟩
    rw [hz]
  · show J.1 ≠ ⟨0, 0, 0, 0⟩
    intro hz
    apply h
    show (⟨0, 0, J.1.y, J.1.z⟩ : Num4) = ⟨0, 0, 0, 0⟩
    rw [hz]
  · show J.1 ≠ ⟨0, 0, 0, 0⟩
    intro hz
    apply h
    show (⟨J.1.r, J.1.x, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩
    rw [hz]

/-- A side of the second way that is open after a side of the mark of the pair is gained was open before. -/
theorem a_side_of_the_second_way_open_after_the_pairs_side_is_gained_was_open (t u : Bool)
    (J : TwoWays.Joint2) (h : TwoWays.secondOpen t (TwoWaysGrid.gainPair u J)) :
    TwoWays.secondOpen t J := by
  cases t <;> cases u
  · have h' : (J.1.y ≠ 0 ∨ J.1.z ≠ 0) ∨ (((0 : ℤ) ≠ 0) ∨ (0 : ℤ) ≠ 0) := h
    show (J.1.y ≠ 0 ∨ J.1.z ≠ 0) ∨ (J.2.y ≠ 0 ∨ J.2.z ≠ 0)
    tauto
  · have h' : (((0 : ℤ) ≠ 0) ∨ (0 : ℤ) ≠ 0) ∨ (J.2.y ≠ 0 ∨ J.2.z ≠ 0) := h
    show (J.1.y ≠ 0 ∨ J.1.z ≠ 0) ∨ (J.2.y ≠ 0 ∨ J.2.z ≠ 0)
    tauto
  · have h' : (((0 : ℤ) ≠ 0) ∨ (0 : ℤ) ≠ 0) ∨ (J.2.r ≠ 0 ∨ J.2.x ≠ 0) := h
    show (J.1.r ≠ 0 ∨ J.1.x ≠ 0) ∨ (J.2.r ≠ 0 ∨ J.2.x ≠ 0)
    tauto
  · have h' : (J.1.r ≠ 0 ∨ J.1.x ≠ 0) ∨ (((0 : ℤ) ≠ 0) ∨ (0 : ℤ) ≠ 0) := h
    show (J.1.r ≠ 0 ∨ J.1.x ≠ 0) ∨ (J.2.r ≠ 0 ∨ J.2.x ≠ 0)
    tauto

/-- A joint that is not nothing has a side of the first way open. -/
theorem a_joint_that_is_not_nothing_has_a_side_of_the_first_way_open (J : TwoWays.Joint2)
    (h : J ≠ TwoWaysGrid.zeroJ) : TwoWays.firstOpen true J ∨ TwoWays.firstOpen false J := by
  by_contra hc
  apply h
  have h1 : J.1 = ⟨0, 0, 0, 0⟩ := by
    by_contra hh
    exact hc (Or.inl hh)
  have h2 : J.2 = ⟨0, 0, 0, 0⟩ := by
    by_contra hh
    exact hc (Or.inr hh)
  exact Prod.ext h1 h2

/-- A joint that is not nothing has a side of the second way open. -/
theorem a_joint_that_is_not_nothing_has_a_side_of_the_second_way_open (J : TwoWays.Joint2)
    (h : J ≠ TwoWaysGrid.zeroJ) : TwoWays.secondOpen true J ∨ TwoWays.secondOpen false J := by
  by_contra hc
  apply h
  have key : ¬ (((J.1.r ≠ 0 ∨ J.1.x ≠ 0) ∨ (J.2.r ≠ 0 ∨ J.2.x ≠ 0)) ∨
      ((J.1.y ≠ 0 ∨ J.1.z ≠ 0) ∨ (J.2.y ≠ 0 ∨ J.2.z ≠ 0))) := hc
  have a1 : J.1.r = 0 := by by_contra hh; exact key (by tauto)
  have a2 : J.1.x = 0 := by by_contra hh; exact key (by tauto)
  have a3 : J.1.y = 0 := by by_contra hh; exact key (by tauto)
  have a4 : J.1.z = 0 := by by_contra hh; exact key (by tauto)
  have b1 : J.2.r = 0 := by by_contra hh; exact key (by tauto)
  have b2 : J.2.x = 0 := by by_contra hh; exact key (by tauto)
  have b3 : J.2.y = 0 := by by_contra hh; exact key (by tauto)
  have b4 : J.2.z = 0 := by by_contra hh; exact key (by tauto)
  exact Prod.ext (Num4.ext a1 a2 a3 a4) (Num4.ext b1 b2 b3 b4)

/-- 1. A MAKING OF THE PAIR OPENS NO SIDE OF EITHER WAY. After a making of the mark of the pair at a place, a
side of a way can be gained only at that place, and only if it could be gained there before. -/
theorem a_making_of_the_mark_of_the_pair_opens_no_side_of_either_way (w : Bool) (p q : V3) (s u : Bool)
    (Ψ : TwoWaysGrid.JField) (h : TwoWaysGrid.openAt w q s (TwoWaysGrid.madePairF p u Ψ)) :
    q = p ∧ TwoWaysGrid.openAt w p s Ψ := by
  cases w
  · have h' : ∃ p' : V3, TwoWays.secondOpen s (TwoWaysGrid.madePairF p u Ψ p' q) := h
    obtain ⟨p', hp'⟩ := h'
    by_cases hc : p' = p ∧ q = p
    · rw [hc.1, hc.2, what_a_making_of_the_mark_of_the_pair_leaves_at_its_place] at hp'
      refine ⟨hc.2, ?_⟩
      show ∃ p'' : V3, TwoWays.secondOpen s (Ψ p'' p)
      exact ⟨p, a_side_of_the_second_way_open_after_the_pairs_side_is_gained_was_open s u _ hp'⟩
    · rw [what_a_making_of_the_mark_of_the_pair_leaves_elsewhere p p' q u Ψ hc] at hp'
      exact absurd hp' (nothing_has_no_side_of_the_second_way_open s)
  · have h' : ∃ q' : V3, TwoWays.firstOpen s (TwoWaysGrid.madePairF p u Ψ q q') := h
    obtain ⟨q', hq'⟩ := h'
    by_cases hc : q = p ∧ q' = p
    · rw [hc.1, hc.2, what_a_making_of_the_mark_of_the_pair_leaves_at_its_place] at hq'
      refine ⟨hc.1, ?_⟩
      show ∃ q'' : V3, TwoWays.firstOpen s (Ψ p q'')
      exact ⟨p, a_side_of_the_first_way_open_after_the_pairs_side_is_gained_was_open s u _ hq'⟩
    · rw [what_a_making_of_the_mark_of_the_pair_leaves_elsewhere p q q' u Ψ hc] at hq'
      exact absurd hq' (nothing_has_no_side_of_the_first_way_open s)

/-- 2. SO IT TURNS NO WAY THAT IS ON A SIDE. If a making of the mark of the pair can run at a place, and a
way's other side is shut there, then after the making that way is wholly at the place on its side. -/
theorem after_a_making_of_the_mark_of_the_pair_a_way_with_its_other_side_shut_is_wholly_there_on_its_side
    (w : Bool) (p : V3) (s u : Bool) (Ψ : TwoWaysGrid.JField)
    (hrun : TwoWaysGrid.openPairAt p u Ψ) (hshut : ¬ TwoWaysGrid.openAt w p (!s) Ψ) :
    TwoWaysGrid.openAt w p s (TwoWaysGrid.madePairF p u Ψ) ∧
      ¬ TwoWaysGrid.openAt w p (!s) (TwoWaysGrid.madePairF p u Ψ) ∧
      ∀ (q : V3) (t : Bool), q ≠ p → ¬ TwoWaysGrid.openAt w q t (TwoWaysGrid.madePairF p u Ψ) := by
  have hne : TwoWaysGrid.gainPair u (Ψ p p) ≠ TwoWaysGrid.zeroJ := hrun
  have hshut' : ¬ TwoWaysGrid.openAt w p (!s) (TwoWaysGrid.madePairF p u Ψ) := fun h =>
    hshut (a_making_of_the_mark_of_the_pair_opens_no_side_of_either_way w p p (!s) u Ψ h).2
  refine ⟨?_, hshut', ?_⟩
  · have hsome : TwoWaysGrid.openAt w p true (TwoWaysGrid.madePairF p u Ψ) ∨
        TwoWaysGrid.openAt w p false (TwoWaysGrid.madePairF p u Ψ) := by
      cases w
      · rcases a_joint_that_is_not_nothing_has_a_side_of_the_second_way_open _ hne with h1 | h1
        · left
          show ∃ p' : V3, TwoWays.secondOpen true (TwoWaysGrid.madePairF p u Ψ p' p)
          exact ⟨p, by rw [what_a_making_of_the_mark_of_the_pair_leaves_at_its_place]; exact h1⟩
        · right
          show ∃ p' : V3, TwoWays.secondOpen false (TwoWaysGrid.madePairF p u Ψ p' p)
          exact ⟨p, by rw [what_a_making_of_the_mark_of_the_pair_leaves_at_its_place]; exact h1⟩
      · rcases a_joint_that_is_not_nothing_has_a_side_of_the_first_way_open _ hne with h1 | h1
        · left
          show ∃ q' : V3, TwoWays.firstOpen true (TwoWaysGrid.madePairF p u Ψ p q')
          exact ⟨p, by rw [what_a_making_of_the_mark_of_the_pair_leaves_at_its_place]; exact h1⟩
        · right
          show ∃ q' : V3, TwoWays.firstOpen false (TwoWaysGrid.madePairF p u Ψ p q')
          exact ⟨p, by rw [what_a_making_of_the_mark_of_the_pair_leaves_at_its_place]; exact h1⟩
    cases s
    · rcases hsome with h1 | h1
      · exact absurd h1 hshut'
      · exact h1
    · rcases hsome with h1 | h1
      · exact h1
      · exact absurd h1 hshut'
  · intro q t hq h
    exact hq (a_making_of_the_mark_of_the_pair_opens_no_side_of_either_way w p q t u Ψ h).1

end APFSib.PairMakingThm
