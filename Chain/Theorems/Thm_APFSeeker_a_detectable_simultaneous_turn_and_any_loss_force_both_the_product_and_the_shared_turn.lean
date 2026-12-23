/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
title: The exact product needs just some loss and some detectable simultaneous turn under the stated stability and additivity hypotheses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The exact product needs just some loss and some detectable simultaneous turn under the stated stability and additivity hypotheses. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_loss_anywhere_and_one_surviving_contrast_force_the_exact_joint_reading

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

variable [IsAddTorsionFree V]

theorem sharp (st : stable R) :
    exactOn R true ↔ ¬ Function.Injective R ∧
      ∃ X, R (knockFirst (knockSecond X)) ≠ R X := by
  rw [lossIff st]
  simp only [part,if_true,map_sub,sub_ne_zero]
  exact and_congr_right fun _ => exists_congr fun _ => ne_comm

omit [IsAddTorsionFree V] in
theorem record235 (h : exactOn R true) (X : JointM) :
    R (knockFirst X) = R (knockSecond X) ∧
    R (knockFirst (knockSecond X)) = -R X := by
  rw [← map_neg,h,h]
  constructor <;> ext <;> simp [number,productReading,knockFirst,knockSecond] <;> ring

theorem derived (st : stable R) (loss : ¬ Function.Injective R)
    (signal : ∃ X, R (knockFirst (knockSecond X)) ≠ R X) :
    exactOn R true ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
      R (knockFirst (knockSecond X)) = -R X := by
  have h := (sharp st).mpr ⟨loss,signal⟩
  exact ⟨h,record235 h⟩

end Seeker.Loss318
