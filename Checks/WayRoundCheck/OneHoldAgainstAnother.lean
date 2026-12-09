/-
A check file, beside the tree (Sib, 8 December 2026). Imports row 492's theorems only.

The ruling of 21 November 06:10 HST: what is recorded is the way round of one hold against another,
not the way round of each by itself. Read in row 492's world, with "what a run finds" as whether the
field it leaves at a place is nought:
1. Turning every hold by the same unit changes nothing any run finds, at any place (row 492's
   every_run_goes_with_the_common_knock, and iTurn undone by three more).
2. Turning one hold a quarter against another does change what a run finds: two holds two places
   apart on the first axis, two ticks along it and a making on the with-axis side at the far place
   leave nought there when the second hold is i against the first, and not when it is one.
At nought links. No claim that this reading of "recorded" is the author's.
-/
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links APFOne.AWaysCarrying

namespace SibWayRound

def zero4 : Num4 := ⟨0, 0, 0, 0⟩

theorem iTurn_eq_zero_iff (v : Num4) : iTurn v = zero4 ↔ v = zero4 := by
  obtain ⟨r, x, y, z⟩ := v
  simp only [iTurn_apply, zero4, Num4.mk.injEq]
  omega

/-- 1. Each hold by itself: turning the whole field by the common unit changes nothing any run
finds nought or not, at any place, through any links. -/
theorem the_way_round_of_every_hold_together_is_unseen_by_every_run
    (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (ψ : V3 → Num4) (p : V3) :
    runW L l (fun x => iTurn (ψ x)) p = zero4 ↔ runW L l ψ p = zero4 := by
  rw [every_run_goes_with_the_common_knock]
  exact iTurn_eq_zero_iff _

def noughtL : Fin 3 → V3 → ZMod 4 := fun _ _ => 0

/-- Two holds: one at the origin, `v` at two places along the first axis, each with the axis. -/
def twoHolds (v : Num4) : V3 → Num4 := fun p =>
  if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then ⟨1, 0, 0, 0⟩
  else if p.x = 2 ∧ p.y = 0 ∧ p.z = 0 then v else zero4

def far : V3 := ⟨2, 0, 0⟩

/-- Two ticks along the first axis, then a making on the with-axis side at the far place. -/
def run2 : List WorldStep := [.tick 0, .tick 0, .make far true]

/-- 2. One hold against another: with the second hold one, the run finds something at the far
place; with it i against the first, nothing. -/
theorem the_way_round_of_one_hold_against_another_is_seen :
    runW noughtL run2 (twoHolds ⟨1, 0, 0, 0⟩) far ≠ zero4 ∧
      runW noughtL run2 (twoHolds ⟨0, 1, 0, 0⟩) far = zero4 := by
  decide

end SibWayRound
