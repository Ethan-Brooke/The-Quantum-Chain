/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_one_loss_anywhere_and_one_surviving_contrast_force_the_exact_joint_reading
title: One collision and one surviving contrast exactly characterize which information remains
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: One collision and one surviving contrast exactly characterize which information remains. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_kernel_of_a_stable_reader_is_fixed_by_just_two_lost_directions

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

variable [IsAddTorsionFree V]

theorem select (st : stable R) (d : Bool) (loss : ¬ Function.Injective R)
    {X : JointM} (signal : R (part d X) ≠ 0) : exactOn R d := by
  have live : R (plane d 1 0) ≠ 0 := fun e => signal ((partZero st d X).mpr (Or.inl e))
  intro A B
  rw [classify st]
  constructor
  · exact fun h => h d live
  intro eq e he
  by_cases k : e = d
  · exact k.symm ▸ eq
  exfalso
  apply loss
  apply full st
  intro j
  have u : j = d ∨ j = e := by
    cases d <;> cases e <;> cases j <;> simp_all only [not_true_eq_false, or_true, true_or]
  rcases u with rfl|rfl
  · exact live
  · exact he

theorem lossIff (st : stable R) (d : Bool) :
    exactOn R d ↔ ¬ Function.Injective R ∧ ∃ X, R (part d X) ≠ 0 := by
  constructor
  · intro exactR
    constructor
    · intro inj
      have eq : number d (plane (!d) 1 0) = number d 0 := by cases d <;> decide
      have bad := inj ((exactR _ _).mpr eq)
      have at00 := congrArg (fun A : JointM => A 0 0) bad
      cases d <;> simp [plane] at at00
    · refine ⟨plane d 1 0, ?_⟩
      intro e
      have z := (exactR _ 0).mp (e.trans (map_zero R).symm)
      have n : number d (part d (plane d 1 0)) ≠ number d 0 := by cases d <;> decide
      exact n z
  · rintro ⟨loss,X,live⟩
    exact select st d loss live

end Seeker.Loss318
