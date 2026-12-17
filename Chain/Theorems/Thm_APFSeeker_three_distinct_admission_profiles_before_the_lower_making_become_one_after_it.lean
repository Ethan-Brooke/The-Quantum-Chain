/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_three_distinct_admission_profiles_before_the_lower_making_become_one_after_it
title: The complete set of admitted continuations has three different answers before the lower making and one after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The complete set of admitted continuations has three different answers before the lower making and one after it. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_common_suffix_distinguishes_the_three_lower_answers_at_any_capacity
import Theorems.Thm_APFSeeker_an_earlier_positive_test_identifies_the_balanced_routes_before_the_lower_making

set_option autoImplicit false

namespace Seeker.Fixed204

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

theorem upperClass (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,upWord b⟩ ↔ b = none ∧ 8 ≤ cap C gTwo := by
  rw [upperIff C hc hr s b,← fromInputs,testIff]

theorem unique (b d : Option Bool) (a : b = none ↔ d = none)
    (n : b ≠ some false ↔ d ≠ some false) : b = d := by
  rcases b with _|(_|_) <;> rcases d with _|(_|_) <;> simp_all

theorem threeClasses (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (fit : 8 ≤ cap C gTwo) (s : Bool) (b d : Option Bool) :
    (∀ (k : Ctx) (w : Word Fr gTwo k),
       InClass C gTwo (launch s) ⟨k,(whole b).append w⟩ ↔
       InClass C gTwo (launch s) ⟨k,(whole d).append w⟩) ↔ b = d := by
  constructor
  · intro h
    have a : InClass C gTwo (launch s) ⟨gTwo,upWord b⟩ ↔
        InClass C gTwo (launch s) ⟨gTwo,upWord d⟩ := h _ upper
    have n : InClass C gTwo (launch s) ⟨gTwo,checkedN b⟩ ↔
        InClass C gTwo (launch s) ⟨gTwo,checkedN d⟩ := h _ inspectN
    rw [upperClass C hc hr,upperClass C hc hr,and_iff_left fit,and_iff_left fit] at a
    rw [inputIff C hc hr,inputIff C hc hr,and_iff_left fit,and_iff_left fit] at n
    exact unique b d a n
  · rintro rfl k w; exact Iff.rfl

theorem oneClass (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b d : Option Bool) :
    ∀ (k : Ctx) (w : Word Fr gTwo k),
       InClass C gTwo (launch s) ⟨k,(downWord b).append w⟩ ↔
       InClass C gTwo (launch s) ⟨k,(downWord d).append w⟩ :=
  fun _ => sameFuture C hc hr s b d

theorem sameBook (b d : Option Bool) :
    (arrival b).1.1 = (arrival d).1.1 ∧ (arrival b).2 = (arrival d).2 ∧
    charge (whole b) = charge (whole d) ∧ fromO (wave b) = fromO (wave d) := by
  rw [allCost,allCost,(fixedLeft b).1,(fixedLeft d).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Seeker.Fixed204
