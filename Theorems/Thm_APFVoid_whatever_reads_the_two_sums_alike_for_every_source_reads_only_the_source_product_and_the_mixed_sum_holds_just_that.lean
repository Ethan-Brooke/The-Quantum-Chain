/-
name: APFVoid_whatever_reads_the_two_sums_alike_for_every_source_reads_only_the_source_product_and_the_mixed_sum_holds_just_that
title: Whatever reads the two sums alike for every source reads only the source product, and the mixed sum holds just that
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mixedIff: the mixed sums of two sources are the same exactly when the sources have the same product.
 2. factors: a function of the finished sum gives the two sums one answer for every source exactly when it is a function of the source product. Nothing
    is asked of the function.
 3. reached: the same for any chosen set of sources, said of that set alone.
note: Void: that a reader must read the two alike is not shown, and no input is found that asks it. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoSumsAsArraysAndOneSourceForEachProduct
import Theorems.Thm_APFVoid_on_the_room_reached_from_the_original_launch_the_pair_of_labels_and_the_two_sums_with_a_kept_reference_are_two_tests_each_run_and_paid

set_option autoImplicit false

namespace Astra.SumCommon316

open APFSib.JointSheets APFSib.TwoSums

open Seeker.Meet317 (port)

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

open Seeker.Sheet222

/-- The mixed sum itself is a loss of information, before any readout. -/
theorem mixedIff (A B : JointM) :
    sum true A = sum true B ↔ productReading A = productReading B := by
  constructor
  · intro h
    have p := congrFun (congrFun h 0) 0
    have q := congrFun (congrFun h 0) 1
    apply Zsqrtd.ext <;>
      simp [sum,turned,knockFirst,knockSecond,productReading] at p q ⊢ <;> omega
  · intro h
    have p := congrArg Zsqrtd.re h
    have q := congrArg Zsqrtd.im h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sum,turned,knockFirst,knockSecond,productReading] at p q ⊢ <;> omega

theorem sectionReading (z : GaussianInt) : productReading (representative z) = z := by
  apply Zsqrtd.ext <;> simp [representative,productReading]

/-- For every function on raw sums, equality in the two experiments is
    equivalent to one common function of the source product. No additivity,
    target dimension, faithfulness or knock covariance of the reader is used. -/
theorem factors {T : Type*} (R : JointM → T) :
    (∀ A, R (sum false A) = R (sum true A)) ↔
    ∃ F : GaussianInt → T, ∀ o A, R (sum o A) = F (productReading A) := by
  constructor
  · intro same
    refine ⟨fun z => R (sum true (representative z)),?_⟩
    intro o A
    have eq := congrArg R ((mixedIff A (representative (productReading A))).mpr (sectionReading _).symm)
    cases o
    · exact (same A).trans eq
    · exact eq
  · rintro ⟨F,h⟩ A
    exact (h false A).trans (h true A).symm

/-- On a restricted set of reached inputs no closure or test on arbitrary
    arrays is implicit. This formulation needs no choice of representatives. -/
theorem reached {T : Type*} (S : Set JointM) (R : JointM → T) :
    (∀ A ∈ S, R (sum false A) = R (sum true A)) ↔
    ∀ A ∈ S, ∀ B ∈ S, ∀ o p, productReading A = productReading B →
      R (sum o A) = R (sum p B) := by
  constructor
  · intro h A a B b o p e
    have t := congrArg R ((mixedIff _ _).mpr e)
    cases o <;> cases p
    · exact (h A a).trans (t.trans (h B b).symm)
    · exact (h A a).trans t
    · exact t.trans (h B b).symm
    · exact t
  · intro h A a
    exact h A a A a false true rfl

end Astra.SumCommon316
