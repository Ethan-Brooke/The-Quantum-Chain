/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFB02_every_hold_of_the_records_is_holdStep_of_a_permutation_with_some_turned_over_and_every_such_step_is_a_hold_so_K1s_hold_step_is_forced_by_the_readings_of_14_November
title: Every hold of the records is K1's hold step, of a permutation with some distinctions turned over, and
 every such step is a hold; so K1's hold step is forced by the readings of 14 November
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 22:19 Pacific: "Proceed", to this seat's next
 steps of 22:17: BASIS version 3, then lead L11 (whether K1's choices quarterOn, holdStep, rearrange and
 rename are forced). A direction; not a ruling. Rulings used, by the records on file: 2026-11-14 11:33 HST,
 "They are correct" (RULING_hold_readings_2026-11-14): the two readings of a hold, NothingDrawn and
 StillHeldAfter. Imported and used: Thm_APFB02_hold_rearranges_distinctions (2026-11-14),
 rearranged_of_nothing_drawn. Set beside it and not imported: Thm_APFB02_hold_is_a_quarter_turn (2026-11-14),
 and Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_..., whose last
 statement has Spencer-Brown's modulator step its two outputs by quarterOn 3 7.
status: PROVED. Statement 1 is from the two readings of 14 November, as typed. Statements 2 and 3 have no
 hypothesis beyond their data. Nothing is derived from the six inputs alone.
statement: in words. Records are read as the states, each distinction read as its own side.
 1. A map of records under which nothing is drawn and every combination of sides is still held after it is K1's
    hold step: a permutation of the distinctions with some of them turned over.
 2. Every such step is a hold in both senses: nothing is drawn, and every combination is still held after.
 3. So the quarter turn of a pair, K1's quarterOn, is a hold in both senses.
note: What it shows, for lead L11. K1's holdStep, with its parts rearrange and rename, is not a free choice: by
 statements 1 and 2 it is exactly the holds of the readings ruled on 14 November. quarterOn is that step for
 one pair with one of them turned over. It is pinned twice on file: by Spencer-Brown's modulator, which steps
 its two outputs by it; and, of a region, by the 14 November file on the quarter turn, under sentence IV
 (something moves one opposition and is not back in two), which is a named hypothesis there and not ruled.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFB02_hold_rearranges_distinctions
import Definitions.Def_APFPaper5_K1_Moves

set_option autoImplicit false

namespace APFB02.TheHoldStepIsForced

open APFB02 APFPaper5.K1

/-- **1. Every hold of the records is K1's hold step.** -/
theorem every_hold_of_the_records_is_K1s_hold_step {D : Type*} [Finite D]
    (g : (D → Bool) → D → Bool)
    (hdrawn : NothingDrawn (fun d x => x d) g) (hafter : StillHeldAfter (fun d x => x d) g) :
    ∃ (sigma : D ≃ D) (f : D → Bool), g = holdStep f sigma := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn (fun d x => x d) g hdrawn hafter
  refine ⟨sigma, f, funext fun x => funext fun d => ?_⟩
  rw [hread d x]
  rfl

/-- **2. Every such step is a hold in both senses.** -/
theorem every_hold_step_draws_nothing_and_leaves_every_combination_held {D : Type*}
    (f : D → Bool) (sigma : D ≃ D) :
    NothingDrawn (fun d x => x d) (holdStep f sigma) ∧
      StillHeldAfter (fun d x => x d) (holdStep f sigma) := by
  refine ⟨fun d => ⟨sigma d, f d, fun x => rfl⟩, fun S v => ⟨fun e => xor (f (sigma.symm e)) (v (sigma.symm e)),
    fun e _ => ?_⟩⟩
  change xor (f e) (xor (f (sigma.symm (sigma e))) (v (sigma.symm (sigma e)))) = v e
  rw [Equiv.symm_apply_apply]
  cases f e <;> simp

/-- **3. So K1's quarter turn of a pair is a hold in both senses.** -/
theorem so_the_quarter_turn_of_a_pair_is_a_hold {D : Type*} [DecidableEq D] (d1 d2 : D) :
    NothingDrawn (fun d x => x d) (quarterOn d1 d2) ∧
      StillHeldAfter (fun d x => x d) (quarterOn d1 d2) :=
  every_hold_step_draws_nothing_and_leaves_every_combination_held _ _

end APFB02.TheHoldStepIsForced
