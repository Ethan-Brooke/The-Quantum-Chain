/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFB02_a_hold_step_keeps_each_distinction_apart_just_when_it_moves_none_and_every_hold_step_loses_nothing_so_a_quarter_turn_meets_the_ruling_of_18_November_read_jointly_not_one_by_one
title: A hold step keeps each distinction apart just when it moves none, and every hold step loses nothing; so a
 quarter turn meets the ruling of 18 November read jointly, not one by one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 07:59 Pacific: "Proceed". Sib's page of 00:35 sets
 out three things a free knock would need, each the author's: (A) way (a) or a rule that bills only what a wire
 draws; (B) the ruling of 18 November read as "loses nothing"; (C) states where the ring is not settled not
 counting, or rings that erase nothing. This file bears on (B). Rulings used, by the records on file: 2026-11-14
 11:33 HST, the two readings of a hold (row 390: every hold of the records is K1's hold step); 2026-11-18 14:37
 HST, a process that keeps no record erases nothing held; 2026-11-28 11:26 Pacific, R4: "held" in that ruling is
 the distinctions. Set beside it and not imported: this seat's row 100 (pass 275), which types the ruling of 18
 November one distinction at a time: a closed word that keeps no record takes no two states that differ in a
 distinction to two that agree in it. Imported: K1's moves.
status: PROVED. No hypothesis beyond the data. Nothing is derived from the six inputs alone.
statement: in words. Records are read as the states, each distinction read as its own side.
 1. A hold step takes no two states that differ in a distinction to two that agree in it, for every distinction,
    just when it moves no distinction.
 2. Every hold step loses nothing: two states it takes to one were one.
 3. So a quarter turn of two different distinctions does not keep each of them apart, and loses nothing.
note: What it shows, for (B). By the readings ruled on 14 November every hold is a hold step (row 390), and a
 hold may rearrange the distinctions. Row 100's form, one distinction at a time, holds of a hold step only where
 it rearranges nothing (statement 1). So wherever a hold that keeps no record moves one distinction to another,
 as the knock does to a place's two outputs once they are distinctions (call 1; row 376; Sib's row 398, statement
 8), row 100's form fails. The form read jointly, that no two states that differ in some distinction are taken
 to two that agree in every distinction, holds of every hold step (statement 2). That is R4's "held is the
 distinctions", read of the distinctions together. Row 100's form is this seat's typing, and it is stronger than
 the words of R4. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K1_Moves

set_option autoImplicit false

namespace APFB02.TheRulingOf18NovemberReadJointly

open APFPaper5.K1

/-- **1. A hold step keeps each distinction apart just when it moves none.** -/
theorem a_hold_step_keeps_each_distinction_apart_just_when_it_moves_no_distinction {D : Type*} [DecidableEq D]
    (f : D → Bool) (sigma : D ≃ D) :
    (∀ (d : D) (x y : D → Bool), x d ≠ y d → holdStep f sigma x d ≠ holdStep f sigma y d) ↔
      ∀ d, sigma d = d := by
  constructor
  · intro h d
    by_contra hd
    apply h d (fun _ => false) (Function.update (fun _ => false) d true) (by simp)
    change xor (f d) false = xor (f d) (Function.update (fun _ => false) d true (sigma d))
    rw [Function.update_of_ne hd]
  · intro hs d x y hxy
    change xor (f d) (x (sigma d)) ≠ xor (f d) (y (sigma d))
    rw [hs d]
    cases f d <;> simpa using hxy

/-- **2. Every hold step loses nothing.** -/
theorem every_hold_step_loses_nothing {D : Type*} (f : D → Bool) (sigma : D ≃ D) :
    Function.Injective (holdStep f sigma) := by
  intro x y h
  funext d
  have e := congrFun h (sigma.symm d)
  change xor (f (sigma.symm d)) (x (sigma (sigma.symm d))) =
    xor (f (sigma.symm d)) (y (sigma (sigma.symm d))) at e
  rw [Equiv.apply_symm_apply] at e
  cases f (sigma.symm d) <;> simpa using e

/-- **3. So a quarter turn of two different distinctions does not keep each apart, and loses nothing.** -/
theorem so_a_quarter_turn_of_two_different_distinctions_does_not_keep_each_apart_and_loses_nothing
    {D : Type*} [DecidableEq D] (d1 d2 : D) (h : d1 ≠ d2) :
    ¬ (∀ (d : D) (x y : D → Bool), x d ≠ y d → quarterOn d1 d2 x d ≠ quarterOn d1 d2 y d) ∧
      Function.Injective (quarterOn d1 d2) := by
  refine ⟨fun hk => ?_, every_hold_step_loses_nothing _ _⟩
  have hs := (a_hold_step_keeps_each_distinction_apart_just_when_it_moves_no_distinction _ _).1 hk d1
  rw [Equiv.swap_apply_left] at hs
  exact h hs.symm

end APFB02.TheRulingOf18NovemberReadJointly
