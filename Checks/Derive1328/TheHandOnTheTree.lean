import Derive1328.TheHand
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.CarryingAndTheKnock
open APFOne.Mirror

namespace APFSib.TheHandOnTheTree

/-- The carrying at a place of one of the tree's runs through links: the number held alone at `p`, run, read at `p`. -/
def carryOne (L : APFOne.Quarter.LinksQ) (l : List OneStep) (p : V3) (v : Num4) : Num4 :=
  runThrough L l (onlyAt p v) p

theorem const_turn_links (L : APFOne.Quarter.LinksQ) : APFOne.Quarter.turnLinksAll (fun _ => (1 : ZMod 4)) L = L := by
  funext k q; simp [APFOne.Quarter.turnLinksAll, turnLinks]

/-- 1. **Every run of the tree's steps through any links goes with the common knock.** Read off the tree's
`runThrough_turned` with the same turn at every place. -/
theorem every_run_goes_with_the_common_knock (L : APFOne.Quarter.LinksQ) (l : List OneStep) (ψ : V3 → Num4) :
    runThrough L l (fun x => iTurn (ψ x)) = fun x => iTurn (runThrough L l ψ x) := by
  have h := runThrough_turned (fun _ => (1 : ZMod 4)) L l ψ
  rw [const_turn_links] at h
  exact h

/-- 2. **So the carrying of every run, at every place, goes with the knock.** -/
theorem a_ways_carrying_goes_with_the_knock (L : APFOne.Quarter.LinksQ) (l : List OneStep) (p : V3) (v : Num4) :
    carryOne L l p (iTurn v) = iTurn (carryOne L l p v) := by
  have e : onlyAt p (iTurn v) = fun x => iTurn (onlyAt p v x) := by
    funext x; simp only [onlyAt]; split_ifs
    · rfl
    · exact iTurn_zero.symm
  simp only [carryOne, e, every_run_goes_with_the_common_knock]

/-- 3. **The hand of a way's carrying is the knock's, on the tree's own steps and any links.** Where the carrying
carries two complex-independent numbers, of 13:28's two branches only the first holds. -/
theorem the_hand_of_a_ways_carrying_is_the_knocks (L : APFOne.Quarter.LinksQ) (l : List OneStep) (p : V3)
    (hspan : ∃ q1 q2, det2 (toC (carryOne L l p q1)) (toC (carryOne L l p q2)) ≠ 0) :
    (∀ q, carryOne L l p (iTurn q) = iTurn (carryOne L l p q)) ∧
      ¬ (∀ q, carryOne L l p (iTurn q) = iTurn (iTurn (iTurn (carryOne L l p q)))) := by
  refine ⟨a_ways_carrying_goes_with_the_knock L l p, fun h3 => ?_⟩
  obtain ⟨q1, q2, h⟩ := hspan
  exact h (APFSib.TheHand.det2_zero_of_nought _ (APFSib.TheHand.going_with_the_knock_and_its_reverse_leaves_nought _
    (a_ways_carrying_goes_with_the_knock L l p) h3) q1 q2)

/-- 4. **Naming the hand is naming W-04's count.** The renaming (the tree's mirror, which turns the knock into its
reverse) carries every run through the tube form to the same run through the tube form turned over; and the tube
form turned over has loop count three (minus one) on every even square of the first two axes where the tube form has
one. So "the knock is i" and "W-04's count is one" are one naming. -/
theorem naming_the_hand_is_naming_the_tube_forms_count (l : List OneStep) (n : ZMod 4) (ψ : V3 → Num4) (q : V3) :
    runThrough APFOne.TubeForm.tubeFormLinks l (mirror n ψ) =
        mirror (n + shiftOf l) (runThrough (negLinks APFOne.TubeForm.tubeFormLinks) l ψ) ∧
      (∀ v, conjNum (iTurn v) = iPow 3 (conjNum v)) ∧
      APFOne.Quarter.loopCount (negLinks APFOne.TubeForm.tubeFormLinks) 0 1 q =
        -APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 0 1 q := by
  exact ⟨runThrough_mirror _ l n ψ, conjNum_iTurn, loopCount_negLinks _ 0 1 q⟩

end APFSib.TheHandOnTheTree
