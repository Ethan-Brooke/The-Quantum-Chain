/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_a_single_midpoint_pair_making_keeps_both_terms_and_returns_the_clocks_to_zero
title: The same executable word makes the opposed pair and rereads its key before the common return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The same executable word makes the opposed pair and rereads its key before the common return. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_four_common_first_ticks_put_both_incoming_terms_at_the_joint_writer

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

theorem keepField (b : Option Bool) :
    madePairF middle false (bring (wave b)) = kept (near b) := by
  rw [madePairF,pairValue]
  rfl

theorem pocketStep (b : Option Bool) :
    step jointClock jointClock (.grid _ (.mkPair (1,1) middle false))
      (crossing b) (pocket (near b)) :=
  ⟨pairLive b,Prod.ext (Prod.ext rfl (keepField b).symm) rfl⟩

theorem midOn (v : ℤ) : (pocket v).1.1 midKey = true := by
  change Function.update source.1.1 midKey true midKey = true
  exact Function.update_self ..

theorem pocketRun (b : Option Bool) :
    Executes step jointWrite (crossing b) (pocket (near b)) :=
  ⟨_,pocketStep b,_,⟨midOn _,rfl⟩,rfl⟩

theorem leave (v : ℤ) : Executes step lineOut (pocket v) (finishAt v) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem combined (b : Option Bool) :
    Executes step combine (arrival b) (finishAt (near b)) :=
  (executes_append step _ _ _ _).mpr ⟨_,lineRun b,
    (executes_append step _ _ _ _).mpr ⟨_,pocketRun b,leave _⟩⟩

theorem fullRun {s : Bool} (b : Option Bool) (h : Executes step Coupling.trial (launch s) s0) :
    Executes step (collect b) (launch s) (finishAt (near b)) :=
  (executes_append step _ _ _ _).mpr ⟨_,arrivalRun b h,combined b⟩

theorem bothMakers (b : Option Bool) :
    (arrival b).1.1 midKey = false ∧ (finishAt (near b)).1.1 midKey = true ∧
    (finishAt (near b)).2 = (arrival b).2 := by
  refine ⟨?_,midOn (near b),rfl⟩
  change Function.update (Function.update s3.1.1 fifthKey true) startKey true midKey = false
  rw [Function.update_of_ne (show midKey ≠ startKey by decide),
      Function.update_of_ne (show midKey ≠ fifthKey by decide)]
  change Function.update (Function.update (Function.update s0.1.1 (pairKey hub) true)
    (pairKey north) true) (pairKey hub) true midKey = false
  have h (p : V3) : midKey ≠ pairKey p := by intro e; nomatch e
  rw [Function.update_of_ne (h hub),Function.update_of_ne (h north),Function.update_of_ne (h hub)]
  change decide (midKey = pairKey site) = false
  exact decide_eq_false (h site)

end Seeker.Joint205
