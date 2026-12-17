/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_three_writers_and_both_rereads_run_on_the_same_original_history
title: Three executions of the existing write and keep word reach a cut with both positive home reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Three executions of the existing write and keep word reach a cut with both positive home reads. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_diagonal_arrivals_pass_each_actual_writer_guard

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

theorem serve (p : V3) (s : Room) (hit : gainPair false (fly (left s.1.2) p p) ≠ zeroJ) :
    Executes step (visit p) s (stop p s) := by
  let y := carry s (fly (left s.1.2))
  let z := act (writer p) y
  have onBit : z.1.1 (pairKey p) = true := by
    change Function.update s.1.1 (pairKey p) true (pairKey p) = true
    exact Function.update_self ..
  exact (executes_append step hop (writeServe p) _ _).mpr
    ⟨y,hopRun s,z,⟨hit,rfl⟩,(ServingMotion.executes_iff p _ _).mpr ⟨onBit,rfl⟩⟩

theorem threeStops :
    Executes step (visit hub) s0 s1 ∧ Executes step (visit north) s1 s2 ∧
    Executes step (visit hub) s2 s3 := by
  refine ⟨serve _ _ ?_,serve _ _ ?_,serve _ _ ?_⟩
  · rw [arrival1]
    decide
  · rw [arrival2]
    decide
  · rw [arrival3]
    decide

theorem entries (p : V3) (h : src p) : cut.1.1 (pairKey p) = true := by
  change Function.update (Function.update (Function.update s0.1.1 (pairKey hub) true)
    (pairKey north) true) (pairKey hub) true (pairKey p) = true
  rcases h with rfl|rfl|rfl
  · rw [Function.update_of_ne (by decide : pairKey site ≠ pairKey hub),
      Function.update_of_ne (by decide : pairKey site ≠ pairKey north),
      Function.update_of_ne (by decide : pairKey site ≠ pairKey hub)]
    rfl
  · rw [Function.update_of_ne (by decide : pairKey north ≠ pairKey hub)]
    exact Function.update_self ..
  · exact Function.update_self ..

theorem preReads : Executes step pairReads cut cut := by
  have one (p : V3) (h : src p) : Executes step (checkAt p) cut cut :=
    ⟨cut,⟨entries p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨cut,one site (Or.inl rfl),one north (Or.inr (Or.inl rfl))⟩

theorem toCut {b : Bool} (h : Executes step Coupling.trial (launch b) s0) :
    Executes step untilCut (launch b) cut := by
  obtain ⟨a,d,e⟩ := threeStops
  have u := (executes_append step _ _ _ _).mpr ⟨_,h,a⟩
  have v := (executes_append step _ _ _ _).mpr ⟨_,u,d⟩
  have w := (executes_append step _ _ _ _).mpr ⟨_,v,e⟩
  have z := (executes_append step _ _ _ _).mpr ⟨_,w,flyRun _⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,z,preReads⟩

end Seeker.Clock200
