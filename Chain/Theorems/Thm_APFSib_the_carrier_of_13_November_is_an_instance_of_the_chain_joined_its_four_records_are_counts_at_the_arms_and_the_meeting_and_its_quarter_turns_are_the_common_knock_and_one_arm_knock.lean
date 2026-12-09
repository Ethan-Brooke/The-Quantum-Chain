/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_carrier_of_13_November_is_an_instance_of_the_chain_joined_its_four_records_are_counts_at_the_arms_and_the_meeting_and_its_quarter_turns_are_the_common_knock_and_one_arm_knock
title: The carrier of 13 November is an instance of the chain joined. Its four records are counts at the two
 arms and at the meeting, the fourth after one knock of the second arm. Its common quarter turn is the common
 knock, and its quarter turn of one component is the knock of the second arm.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's "proceed" of 2026-12-03, 10:11 Pacific. The builder's carrier of
 2026-11-13 (APFPaper5.K3, Def_APFPaper5_K3_TwoComponents), read today. This seat's files of 10:07 on the chain
 joined (APFSib.ChainJoined) and its control. This seat's page of 08:56, where this was by hand.
status: PROVED. A join of two SUPPLIED settings. The count here is the sum of the squares of the two parts,
 written out.
statement: in words. With a held pair of the carrier read as what two arms hold:
 1. Its record of the first component is the count at the first arm, of the second the count at the second
    arm, and of the two recombined the count at the meeting, each with nothing done.
 2. Its record of the first recombined with the second after a quarter turn is the count at the meeting after
    one knock of the second arm.
 3. The carrier's common quarter turn is the common knock. Its quarter turn of the second component alone is
    the knock of the second arm.
 4. So each of the carrier's four records is the count after a process that goes with the common knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K3_TwoComponents
import Theorems.Thm_APFSib_the_chain_joined_a_control_the_weight_with_every_process_that_goes_with_the_common_knock_meets_all_six_hypotheses_and_a_flip_of_one_part_of_one_arm_is_seen_at_the_meeting

set_option autoImplicit false

namespace APFSib.ChainJoinedCarrier

open Matrix APFSib.ChainJoined APFPaper5.K3

/-- **Three of the carrier's records are the counts at the two arms and at the meeting, with nothing done.** -/
theorem three_of_the_carriers_records_are_the_counts_at_the_two_arms_and_at_the_meeting (h : Held2) :
    recA h = (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (arm₁ ![h.a1, h.a2, h.b1, h.b2]) ∧
    recB h = (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (arm₂ ![h.a1, h.a2, h.b1, h.b2]) ∧
    recSum h = (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (meet ![h.a1, h.a2, h.b1, h.b2]) :=
  ⟨rfl, rfl, rfl⟩

/-- **The knock of the second arm, on what two arms hold.** -/
theorem the_knock_of_the_second_arm_turns_the_second_arms_number_a_quarter_and_leaves_the_first (h : Held2) :
    (onArm₁ + knockBoth * onArm₂) *ᵥ ![h.a1, h.a2, h.b1, h.b2] = ![h.a1, h.a2, -h.b2, h.b1] := by
  funext i
  fin_cases i <;>
    simp [onArm₁, onArm₂, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **The carrier's fourth record is the count at the meeting after one knock of the second arm.** -/
theorem the_carriers_fourth_record_is_the_count_at_the_meeting_after_one_knock_of_the_second_arm
    (h : Held2) :
    recQuarter h = (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2)
      (meet ((onArm₁ + knockBoth * onArm₂) *ᵥ ![h.a1, h.a2, h.b1, h.b2])) := by
  rw [the_knock_of_the_second_arm_turns_the_second_arms_number_a_quarter_and_leaves_the_first]
  show (h.a1 - h.b2) * (h.a1 - h.b2) + (h.a2 + h.b1) * (h.a2 + h.b1) =
    (h.a1 + -h.b2) * (h.a1 + -h.b2) + (h.a2 + h.b1) * (h.a2 + h.b1)
  ring

/-- **The carrier's common quarter turn is the common knock, and its quarter turn of the second component
alone is the knock of the second arm.** -/
theorem the_carriers_two_quarter_turns_are_the_common_knock_and_the_knock_of_the_second_arm (h : Held2) :
    ![(commonTurn 0 1 h).a1, (commonTurn 0 1 h).a2, (commonTurn 0 1 h).b1, (commonTurn 0 1 h).b2] =
        knockBoth *ᵥ ![h.a1, h.a2, h.b1, h.b2] ∧
    ![(relativeTurn 0 1 h).a1, (relativeTurn 0 1 h).a2, (relativeTurn 0 1 h).b1, (relativeTurn 0 1 h).b2] =
        (onArm₁ + knockBoth * onArm₂) *ᵥ ![h.a1, h.a2, h.b1, h.b2] := by
  constructor
  · funext i
    fin_cases i <;> simp [commonTurn, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [the_knock_of_the_second_arm_turns_the_second_arms_number_a_quarter_and_leaves_the_first]
    funext i
    fin_cases i <;> simp [relativeTurn]

/-- **So each of the carrier's four records is the count after a process that goes with the common knock.**
The process that does nothing, and the knock of the second arm. -/
theorem the_two_processes_behind_the_carriers_four_records_go_with_the_common_knock :
    (1 : Proc) * knockBoth = knockBoth * 1 ∧
    (onArm₁ + knockBoth * onArm₂) * knockBoth = knockBoth * (onArm₁ + knockBoth * onArm₂) :=
  ⟨by simp, APFSib.ChainJoinedControl.each_one_arm_knock_goes_with_the_common_knock.2⟩

end APFSib.ChainJoinedCarrier
