/-
name: APFSib_WhatOneSaysOfAnotherAndATurnTakenWithTheJointOrAgainstIt
title: What one says of another, and a turn taken with the joint or against it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Says: "y is false", said by x. turnBy: a turn of the joint taken with it or against it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_TheProductPartAndTheMirrorPartOfABlockAndATurnOfThePlane
import Theorems.Thm_APFSib_one_pair_leans_neither_way_and_one_choice_for_every_pair_with_three_members_on_one_joint_is_the_same_way_round

set_option autoImplicit false

namespace APFSib.ThreeLiars

/-- What x says of y: "y is false". It holds when x is true exactly when y is not. -/
def Says (x y : Bool) : Prop := x = !y

instance (x y : Bool) : Decidable (Says x y) := by unfold Says; infer_instance

section Occupants

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A turn of the joint by `J`, taken with it (`true`) or against it (`false`). -/
def turnBy (J : V →ₗ[ℝ] V) (way : Bool) : V →ₗ[ℝ] V := if way then J else -J

end Occupants

end APFSib.ThreeLiars
