/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_after_a_common_turn_of_both_ways_to_a_new_axis_the_occupants_tie_is_a_multiple_of_itself_still_opposed_only_with_each_way_raw
title: After a common turn of both ways, one that mixes the two headings of each way, the occupant's tie is a multiple of itself; it is still opposed only, each way still raw, and after the first way gains a side the second can still gain only the other
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:03 Pacific (see
 Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair). A direction. No ruling. Def_APFPaper6_TwoWaysAtAPlace
 (turnBoth: each way acted on by the same pair of numbers, the first heading sent to (1, 0, 1, 0) and the
 second to (0, 1, 0, -1), so that each heading goes to a mix of both). Thm_APFPaper6_what_bears_on_the_joint_of_two_ways
 (a_multiple_of_the_joint_is_the_same_held_state). Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form.
status: Every statement is about SUPPLIED data, the one world's occupant and the joint of Def_APFPaper6_TwoWaysAtAPlace.
 Nothing is derived from the inputs. That a turn mixing the two headings is a reading along another axis
 is quantum form on general knowledge; here it is the one turn turnBoth, not every turn.
statement: in words.
 1. The common turn sends the antisymmetric joint to minus two times its quarter turn.
 2. So the turned tie is a multiple of the tie. That a multiple other than nought is the same held state
    in every context of the world of two ways is on file (a_multiple_of_the_joint_is_the_same_held_state).
 3. After the common turn, the side alike of the mark of the pair still cannot be gained and the side
    opposed still can; each way can still gain either side; after the first gains a side, the second can
    gain only the other.
 4. The same holds of the joint at the one world's tie.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here says how often a side is found.
-/
import Theorems.Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form
import Theorems.Thm_APFPaper6_what_bears_on_the_joint_of_two_ways

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.ByTheTie

/-- 1. The common turn sends the antisymmetric joint to minus two times its quarter turn. -/
theorem the_common_turn_sends_the_antisymmetric_joint_to_a_multiple_of_itself :
    APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet =
      APFPaper6.TwoWays.jcmul 0 (-2) APFPaper6.TwoWays.singlet := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [APFPaper6.TwoWays.turnBoth, APFPaper6.TwoWays.actFirst, APFPaper6.TwoWays.actSecond,
      APFPaper6.TwoWays.opOn, APFPaper6.TwoWays.jcmul, APFPaper6.TwoWays.cmul,
      APFPaper6.TwoWays.singlet, APFPaper6.TurnRule3.nadd]

/-- 3. After the common turn the tie is still opposed only, each way still raw, and the second way can
still gain only the side the first did not. -/
theorem after_the_common_turn_the_tie_is_still_opposed_only_with_each_way_raw :
    ¬ APFPaper6.TwoWaysGrid.pairOpen true (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet) ∧
      APFPaper6.TwoWaysGrid.pairOpen false (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet) ∧
      (∀ s, APFPaper6.TwoWays.firstOpen s (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet)) ∧
      (∀ s, APFPaper6.TwoWays.secondOpen s (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet)) ∧
      ∀ s, APFPaper6.TwoWays.secondOpen (!s)
          (APFPaper6.TwoWays.gainFirst s (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet)) ∧
        ¬ APFPaper6.TwoWays.secondOpen s
          (APFPaper6.TwoWays.gainFirst s (APFPaper6.TwoWays.turnBoth APFPaper6.TwoWays.singlet)) := by
  rw [the_common_turn_sends_the_antisymmetric_joint_to_a_multiple_of_itself]
  refine ⟨?_, ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · simp [APFPaper6.TwoWaysGrid.pairOpen, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWays.singlet,
      APFPaper6.TwoWaysGrid.zeroJ, APFPaper6.TwoWays.jcmul, APFPaper6.TwoWays.cmul]
  · simp [APFPaper6.TwoWaysGrid.pairOpen, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWays.singlet,
      APFPaper6.TwoWaysGrid.zeroJ, APFPaper6.TwoWays.jcmul, APFPaper6.TwoWays.cmul]
  · cases s <;> simp [APFPaper6.TwoWays.firstOpen, APFPaper6.TwoWays.singlet, APFPaper6.TwoWays.jcmul,
      APFPaper6.TwoWays.cmul]
  · cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen,
      APFPaper6.TwoWays.singlet, APFPaper6.TwoWays.jcmul, APFPaper6.TwoWays.cmul]
  · cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen,
      APFPaper6.TwoWays.gainFirst, APFPaper6.TwoWays.singlet, APFPaper6.TwoWays.jcmul,
      APFPaper6.TwoWays.cmul]

/-- 2 and 4. At the one world's tie the turned joint is a multiple of the joint. -/
theorem at_the_one_worlds_tie_the_common_turn_gives_a_multiple_of_the_joint (p0 : V3) :
    APFPaper6.TwoWays.turnBoth (jointAtTheTie p0) =
      APFPaper6.TwoWays.jcmul 0 (-2) (jointAtTheTie p0) := by
  rw [the_joint_at_the_tie_is_the_antisymmetric_joint]
  exact the_common_turn_sends_the_antisymmetric_joint_to_a_multiple_of_itself

end APFOne.ByTheTie
