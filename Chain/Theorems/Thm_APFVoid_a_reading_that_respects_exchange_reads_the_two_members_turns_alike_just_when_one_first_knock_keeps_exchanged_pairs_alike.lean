/-
name: APFVoid_a_reading_that_respects_exchange_reads_the_two_members_turns_alike_just_when_one_first_knock_keeps_exchanged_pairs_alike
title: A reading that respects exchange reads the two members' turns alike just when one first knock keeps exchanged pairs alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For readings of the two members' whole-number array.
 1. swappedStep, exchangeMates: exchange carries the first member's knock to the second's, so the title holds for any reading, additive or not.
 2. productForced: an additive reading that respects exchange, and whose likenesses last through a first knock, is alike on arrays with equal products.
 3. symAndKnock, preservingSymForcesInjective: a reading that keeps the whole array with its exchange added, and whose likenesses last through a first knock,
    tells every two arrays apart.
note: That the joint has such a reading is not proved here. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFSib.JointSheets Astra.Cancel316 Astra.ExchangeCancel316

/-- Exchange conjugates the first physical turn to the second. -/
theorem swappedStep (A : JointM) :
    (knockFirst A.transpose).transpose = knockSecond A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knockFirst,knockSecond,Matrix.transpose_apply]

/-- With literal exchange, it suffices to respect just the equalities between
    exchange mates under a first turn. This does not assume an additive reader. -/
theorem exchangeMates {B : Type*} (R : JointM → B) (swap : ∀ A, R A.transpose = R A) :
    (∀ A, R (knockFirst A.transpose) = R (knockFirst A)) ↔
    (∀ A, R (knockSecond A) = R (knockFirst A)) := by
  have changeSide (A : JointM) : R (knockSecond A) = R (knockFirst A.transpose) := by
    rw [← swappedStep]; exact swap _
  constructor <;> intro h A
  · exact (changeSide A).trans (h A)
  · exact (changeSide A).symm.trans (h A)

/-- On the full raw domain, exchange and a first turn acting on delivered
    answers force every additive reading to agree on equal products. -/
theorem productForced {B : Type*} [AddCommGroup B] (R : JointM →+ B)
    (swap : ∀ A, R A.transpose = R A)
    (stable : ∀ A D : JointM, R A = R D → R (knockFirst A) = R (knockFirst D))
    {M N : JointM} (same : productReading M = productReading N) : R M = R N := by
  have turn := (exchangeMates R swap).mp (fun A => stable _ _ (swap A))
  have zero : productReading (M-N) = 0 := by
    have re := congrArg Zsqrtd.re same
    have im := congrArg Zsqrtd.im same
    ext <;> simp [productReading] at re im ⊢ <;> omega
  obtain ⟨A,e⟩ := (residualRange _).mpr zero
  apply sub_eq_zero.mp
  rw [← map_sub,← e]
  change R (knockSecond A - knockFirst A) = 0
  rw [map_sub,turn,sub_self]

/-- Preserving the entire symmetric report and making the first knock descend
    has the opposite consequence. Every original integer entry is recoverable. -/
theorem symAndKnock {M N : JointM} (a : sym M = sym N)
    (b : sym (knockFirst M) = sym (knockFirst N)) : M=N := by
  have a0 := congrFun (congrFun a 0) 0
  have a1 := congrFun (congrFun a 1) 1
  have b0 := congrFun (congrFun b 0) 0
  have b1 := congrFun (congrFun b 1) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym,knockFirst,Matrix.transpose_apply] at a0 a1 b0 b1 ⊢ <;> omega

theorem preservingSymForcesInjective {B : Type*} (R : JointM → B)
    (reports : ∀ A D : JointM, R A = R D → sym A = sym D)
    (stable : ∀ A D : JointM, R A = R D → R (knockFirst A) = R (knockFirst D)) :
    Function.Injective R := fun {_ _} eq => symAndKnock (reports _ _ eq) (reports _ _ (stable _ _ eq))

end Astra.DeliveredKnock
