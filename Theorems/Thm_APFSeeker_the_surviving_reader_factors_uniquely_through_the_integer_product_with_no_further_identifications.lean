/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_surviving_reader_factors_uniquely_through_the_integer_product_with_no_further_identifications
title: The product identifies an injective additive copy of the full integer plane inside the reader
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The product identifies an injective additive copy of the full integer plane inside the reader. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

theorem factor (h : exactOn R true) :
    ∃! e : GaussianInt →+ V, Function.Injective e ∧ ∀ A, e (productReading A) = R A := by
  let f : GaussianInt → JointM := fun z => !![z.re,z.im;0,0]
  have sec (z : GaussianInt) : productReading (f z) = z := by
    ext <;> simp [productReading,f]
  have zero : f 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have add (a b : GaussianInt) : f (a+b) = f a + f b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f]
  let e : GaussianInt →+ V :=
    { toFun := fun z => R (f z)
      map_zero' := by rw [zero,map_zero]
      map_add' := fun a b => by rw [add,map_add] }
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · intro a b ea
    have z : productReading (f a) = productReading (f b) := (h _ _).mp ea
    rwa [sec,sec] at z
  · intro A
    exact (h (f (productReading A)) A).mpr (sec _)
  · intro g hg
    apply AddMonoidHom.ext
    intro z
    have q := hg.2 (f z)
    rw [sec] at q
    exact q

end Seeker.Loss318
