import MeetingRepair
import Theorems.Thm_APFPaper6_a_mark_of_the_pair_ties_two_ways_and_the_rule_carries_them_apart

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.TurnWriter

/-- The two individual ways can be found in succession with unlike sides,
and no succession finds them alike. These tests are properties of the preparation. -/
def heldOpposition (J : APFPaper6.TwoWays.Joint2) : Prop :=
  (∃ s, APFPaper6.TiedGrid.canBe J (s,!s)) ∧
    ¬ ∃ s, APFPaper6.TiedGrid.canBe J (s,s)

theorem held_opposition_iff (J : APFPaper6.TwoWays.Joint2) :
    heldOpposition J ↔ pairOpen false J ∧ ¬ pairOpen true J := by
  rw [the_side_on_which_the_two_are_opposed_is_open_iff,the_side_on_which_the_two_are_alike_is_open_iff]
  rfl

/-- For any two ways prepared together at this one place, the local relation
of their two individual readings exactly characterizes original direct repair. -/
theorem exact_repair_from_two_ways (p : V3) (x : St gTwo) (present : x.1.1 (pairKey p) = true)
    (together : atMeeting p x.1.2) :
    Executes step (Word.single (writer p)) (mate p x) x ↔ heldOpposition (x.1.2 p p) := by
  rw [repair_iff_sharp_meeting p x present,held_opposition_iff]
  exact and_iff_right together

/-- Both ways can individually occur on either side, and there is a joint
constraint excluding one corner. The opposed writer nevertheless loses a live corner. -/
theorem mixed_target_three_corners (p : V3) (s t : Bool) :
    APFPaper6.TiedGrid.canBe ((mixedTarget p).1.2 p p) (s,t) ↔ s = true ∨ t = true := by
  change APFPaper6.TiedGrid.canBe (bothField p p p) (s,t) ↔ _
  simp only [bothField,onlyAtJ,true_and,if_true]
  cases s <;> cases t <;>
    simp [APFPaper6.TiedGrid.canBe,APFPaper6.TwoWays.firstOpen,APFPaper6.TwoWays.secondOpen,
      APFPaper6.TwoWays.gainFirst,APFPaper6.MarkWorld.SideOpen]

end APFOne.TurnWriter
#print axioms APFOne.TurnWriter.exact_repair_from_two_ways
#print axioms APFOne.TurnWriter.mixed_target_three_corners
