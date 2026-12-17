/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_no_common_suffix_distinguishes_the_three_lower_answers_at_any_capacity
title: The lower answers remain different as numbers but have the same admission for every typed continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The lower answers remain different as numbers but have the same admission for every typed continuation. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_aligned_service_and_three_full_tasks_survive_the_fixed_first_way_experiment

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

theorem stored (b : Option Bool) :
    ((lowerEnd b).1.2 hub ⟨1,1,-1⟩).1.r = 64 + near b := by
  rw [downExact]
  change (tickSecond 0 (lowerNum b) hub ⟨1,1,-1⟩).1.r = _
  rcases b with _|(_|_) <;> decide +kernel

theorem rawIff (b d : Option Bool) :
    lowerEnd b = lowerEnd d ↔ tickSecond 1 (wave b) hub middle = tickSecond 1 (wave d) hub middle := by
  rw [actualSum,actualSum]
  constructor
  · intro h
    have e := stored b
    rw [h,stored] at e
    rw [add_left_cancel e]
  · intro h
    have e := congrArg (fun x : Joint2 => x.1.y) h
    change near b = near d at e
    rw [downExact,downExact]
    unfold lowerNum
    rw [e]

theorem scalar (b : Option Bool) :
    lowerEnd b = CornerScalar.state (64 + near b,0) (g := gTwo)
      (carry source (tickSecond 0 (onlyAtJ hub fifthPlace (atom 0 (-1) 0 0)))) := by
  rw [downExact]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change tickSecond 0 (lowerNum b) =
    CornerScalar.field (64 + near b,0) (tickSecond 0 (onlyAtJ hub fifthPlace (atom 0 (-1) 0 0)))
  rw [← (CornerScalar.tick _ _ _).2,← CornerScalar.localized]
  unfold lowerNum
  congr 2
  rcases b with _|(_|_) <;> decide +kernel

theorem sameFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool)
    (b d : Option Bool) {k : Ctx} (w : Word Fr gTwo k) :
    InClass C gTwo (launch s) ⟨k,(downWord b).append w⟩ ↔
    InClass C gTwo (launch s) ⟨k,(downWord d).append w⟩ := by
  have a (t : Option Bool) : Executes step (downWord t) (launch s) (lowerEnd t) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,arrivalRun t (exactOriginal C hc hr s).2.1.1, lowerRun t⟩
  have nz (t : Option Bool) : ((64 + near t,0) : ℤ × ℤ) ≠ (0,0) := by
    rcases t with _|(_|_) <;> decide
  rw [Seeker.Close124.fitsAfter C _ (a b),Seeker.Close124.fitsAfter C _ (a d),
    (lastCost b).1,(lastCost d).1,scalar b,scalar d,CornerScalar.word _ (nz b),
    CornerScalar.word _ (nz d)]

end Seeker.Fixed204
