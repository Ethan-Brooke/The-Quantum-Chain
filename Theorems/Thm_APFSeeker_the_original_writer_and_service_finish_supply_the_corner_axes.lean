/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_writer_and_service_finish_supply_the_corner_axes
title: The original first writer, served finish and later four-address field supply the preserved corner axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on named execution, Paper 5 Supplement v7.33 on product inputs, original flatWrite, flatFinish, and Seeker 124's acquired field.
status: Original named W04 service and selected later input.
statement: Both original starting sides reach a common localized graded field at the first native writer, with the same field at the served finish. The actual four-key packet and the following positive first-side projection obey the same rule at their reached pair of places. The raw launch has neither single grade.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_fields_masks_and_two_ticks_preserve_the_corner_axes
import Theorems.Thm_APFSeeker_the_midpoint_has_a_new_address_on_the_five_key_input

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Derivation (flatWrite flatFinish flatCut zeroGain)
open Seeker.Contact (Memory)
open Seeker.Phase126 (Valid axis band height single)

namespace Seeker.Seeds126

theorem writer (m : Memory) : Valid 0 (flatWrite m).1.2 := by
  change Valid 0 (CornerScalar.field zeroGain (onlyAtJ site site TwoWays.singlet))
  rw [← CornerScalar.localized]
  apply single
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem flat (m : Memory) : Valid 0 (flatFinish m).1.2 := writer m

theorem atWrite (b : Bool) (m : Memory) :
    step gTwo gTwo (APFOne.TurnWriter.writer site) (flatCut b m) (flatWrite m) ∧
      Valid 0 (flatWrite m).1.2 := by
  obtain ⟨guard,eq⟩ := Seeker.Derivation.flatResult b m
  exact ⟨⟨guard,eq.symm⟩,writer m⟩

/-- Immediately before this native writer even the home joint violates both possible
axis assignments. The writer is the operation that removes that obstruction. -/
theorem beforeWrite (b : Bool) (m : Memory) (t : ℤ) :
    ¬ Valid t (flatCut b m).1.2 := by
  intro valid
  have atCut := valid site site
  change axis _ (Coupling.twiceQ Derivation.flat (Coupling.source b) site site) at atCut
  have neither (e a : Bool) : ¬ axis e (Coupling.twiceQ Derivation.flat (Coupling.source a) site site) := by
    cases e <;> cases a <;> simp only [axis] <;> decide
  exact neither _ b atCut

theorem four (p q : V3) : Valid (height p + height q)
    (onlyAtJ p q (⟨4,0,0,0⟩,⟨0,4,0,0⟩)) := by
  apply single
  rw [show height p + height q - height p - height q = 0 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem projected (p q : V3) : Valid (height p + height q)
    (onlyAtJ p q (TwoWays.gainFirst true (⟨4,0,0,0⟩,⟨0,4,0,0⟩))) := by
  apply single
  rw [show height p + height q - height p - height q = 0 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The post-service invariant cannot be applied at the unserved launch. -/
theorem rawLaunch (p : V3) (b : Bool) (m : Memory) (t : ℤ) :
    ¬ Valid t (FirstPairRecord.start p b m).1.2 := by
  intro valid
  have atStart := valid p p
  change axis _ (onlyAtJ p p (FirstPairRecord.rawJoint b) p p) at atStart
  rw [onlyAtJ,if_pos ⟨rfl,rfl⟩] at atStart
  have neither (e : Bool) : ¬ axis e (FirstPairRecord.rawJoint b) := by
    cases e <;> cases b <;> simp [axis,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  exact neither _ atStart

end Seeker.Seeds126
