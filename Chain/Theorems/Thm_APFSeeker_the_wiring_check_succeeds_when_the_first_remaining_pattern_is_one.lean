/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_wiring_check_succeeds_when_the_first_remaining_pattern_is_one
title: The full wiring check for residual patterns starting at one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The two-update split of this pass and its unsplit definition.
statement: Splitting at the second update loses no branch. Either second-bit case may still change several marks.
-/
import Definitions.Def_APFSeeker_TheTwoPartsOfTheEightMarkBranchAtTheSecondUpdate

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem firstChoices : firstSteps.all (fun p => p.1 == 69 || p.1 == 68) = true := by
  decide +kernel

theorem reunited (good : ∀ b : Bool, piece b = true) :
    test [1,2,4,8] = true := by
  unfold test
  dsimp only
  rw [Bool.or_eq_true]
  right
  change walk columns states (1027+1) 0 (states 0) [states 0] initial = true
  rw [show states 0 = 69 by decide +kernel]
  rw [walk,if_neg (show 69 ≠ states (0+1) by decide +kernel),List.all_eq_true]
  intro p hp
  change p ∈ firstSteps at hp
  have f := List.all_eq_true.mp firstChoices p hp
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at f
  rcases f with e | e
  · rw [e]; rfl
  · rw [e,show [69].contains 68 = false from rfl,Bool.false_or]
    change walk columns states (1026+1) 0 68 [68,69] p.2 = true
    rw [walk,if_neg (show 68 ≠ states (0+1) by decide +kernel),List.all_eq_true]
    intro yz hy
    have a := List.all_eq_true.mp (good (yz.1.testBit 1)) p hp
    rw [e,show (68 == 69) = false from rfl,Bool.false_or] at a
    have b := (List.all_eq_true.mp (show (branches (Nat.bit true 68) p.2).all
      (fun u => !(u.1.testBit 1 == yz.1.testBit 1) || ([68,69].contains u.1 ||
        walk columns states 1026 0 u.1 (u.1 :: [68,69]) u.2)) = true from a)) yz hy
    simpa only [beq_self_eq_true,Bool.not_true,Bool.false_or] using b

theorem initialOne (good : ∀ b : Bool, piece b = true)
    (rest : ((sortedLists 3 1).map (1 :: ·)).all remaining = true) :
    ((sortedLists 3 1).map (1 :: ·)).all test = true := by
  rw [List.all_eq_true]
  intro v hv
  have ok := List.all_eq_true.mp rest v hv
  rw [remaining,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with rfl | yes
  · exact reunited good
  · exact yes

end Seeker.Force184
