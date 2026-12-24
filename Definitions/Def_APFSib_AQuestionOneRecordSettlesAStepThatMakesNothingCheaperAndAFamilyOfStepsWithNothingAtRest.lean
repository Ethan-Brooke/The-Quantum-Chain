/-
name: APFSib_AQuestionOneRecordSettlesAStepThatMakesNothingCheaperAndAFamilyOfStepsWithNothingAtRest
title: A question one record settles, a step that makes nothing cheaper, and a family of steps with nothing at rest
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: OneRecordSettles, NoCheaper, tellsWhetherTheyAgree, Family, NothingAtRest, twoEnded. With the two controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Definitions.Def_APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound
import Theorems.Thm_APFSib_A_step_on_the_readings_that_changes_no_bill_of_two_readings_is_a_rearrangement_of_the_outputs_with_each_turned_over_or_not_and_has_a_way_back

set_option autoImplicit false

namespace APFSib.FromTheDefinition

open APFSib.RingsFromTheKnock APFSib.HoldFromTheBill

variable {S : Type*}

/-- One record settles a question with two answers: some one output decides it. -/
def OneRecordSettles (q : (S → Bool) → Bool) : Prop := ∃ p, ∀ o o' : S → Bool, o p = o' p → q o = q o'

/-- **No cheaper for the step.** The step keeps no record, so it costs nothing. What one record tells after it, one record tells
without it. -/
def NoCheaper (f : (S → Bool) → S → Bool) : Prop := ∀ p, OneRecordSettles fun o => f o p

/-- **3. Both are needed.** This step of two outputs is its own way back. If it were free, one record would tell whether two outputs agree,
which no one output does. -/
def tellsWhetherTheyAgree (o : Fin 2 → Bool) : Fin 2 → Bool := ![o 0, xor (o 0) (o 1)]

/-- A family of steps: doing nothing is one, one after another is one, and each has its way back. -/
structure Family (H : Set ((S → Bool) → S → Bool)) : Prop where
  nothing : id ∈ H
  after : ∀ f ∈ H, ∀ g ∈ H, f ∘ g ∈ H
  back : ∀ f ∈ H, ∃ g ∈ H, ∀ o, g (f o) = o

/-- **Nothing at rest.** Every distinction the context can make is held: a question with two answers that no hold ever changes has only one
answer. -/
def NothingAtRest (H : Set ((S → Bool) → S → Bool)) : Prop :=
  ∀ q : (S → Bool) → Bool, (∀ f ∈ H, ∀ o, q (f o) = q o) → ∀ o o', q o = q o'

variable [Fintype S]

/-- A two-ended reading of one reading. -/
def twoEnded (A : S → S → ℝ) (o : S → Bool) : ℝ := ∑ p, ∑ q, A p q * (sg (o p) * sg (o q))

end APFSib.FromTheDefinition
