/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_full_kernel_of_a_stable_reader_is_fixed_by_just_two_lost_directions
title: Two tests determine equality on the entire integer joint for every additive torsion free reading stable under both knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Two tests determine equality on the entire integer joint for every additive torsion free reading stable under both knocks. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_nonzero_loss_in_either_integer_plane_forces_loss_of_the_whole_plane
import Theorems.Thm_APFSeeker_both_member_knocks_preserve_a_lost_array_exactly_as_needed_to_split_its_two_parts

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

variable [IsAddTorsionFree V]

theorem partZero (st : stable R) (d : Bool) (X : JointM) :
    R (part d X) = 0 ↔ R (plane d 1 0) = 0 ∨ number d X = 0 := by
  rw [partValue]
  constructor
  · intro h
    by_cases e : number d X = 0
    · exact Or.inr e
    left
    refine oneLost st d _ _ ?_ h
    by_contra! z
    exact e (by ext <;> simp [z.1,z.2])
  · rintro (h|h)
    · exact entire st d h _ _
    · rw [h]
      have z : plane d 0 0 = 0 := by
        cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [plane]
      exact (congrArg R z).trans (map_zero R)

theorem classify (st : stable R) (X Y : JointM) :
    R X = R Y ↔ ∀ d, R (plane d 1 0) ≠ 0 → number d X = number d Y := by
  rw [← sub_eq_zero,← map_sub]
  have key (d : Bool) : R (part d (X-Y)) = 0 ↔
      R (plane d 1 0) = 0 ∨ number d X = number d Y := by
    rw [partZero st, difference,sub_eq_zero]
  constructor
  · intro e d live
    exact ((key d).mp (split st _ e d)).resolve_left live
  · intro g
    have both (d : Bool) : R (part d (X-Y)) = 0 := by
      rw [key]
      by_cases h : R (plane d 1 0) = 0
      · exact .inl h
      · exact .inr (g d h)
    exact recover _ (both false) (both true)

theorem full (st : stable R)
    (both : ∀ d, R (plane d 1 0) ≠ 0) : Function.Injective R := by
  intro X Y h
  have parts (d : Bool) : part d X = part d Y := by
    rw [partValue,partValue,(classify st X Y).mp h d (both d)]
  have e := congrArg₂ (· + ·) (parts false) (parts true)
  have u (Z : JointM) : part false Z + part true Z = (2 : ℤ) • Z := by
    simp [part,two_smul]
  rw [u,u] at e
  ext i j
  have z : (2 : ℤ) * X i j = 2 * Y i j := by
    simpa using congrArg (fun A : JointM => A i j) e
  omega

end Seeker.Loss318
