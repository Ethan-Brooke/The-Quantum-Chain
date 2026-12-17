/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_three_home_tasks_are_all_met_at_the_cut_and_after_the_closing_lap
title: The three site indexed full task families hold together at both aligned boundaries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The three site indexed full task families hold together at both aligned boundaries. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_writers_and_both_rereads_run_on_the_same_original_history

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

theorem useKeeper (C : NNReal) (hr : Respects C) (p : V3) (x : Room)
    (F : JField) (e : x.1.1 (pairKey p) = true) :
    servedAt C hr p (carry (ServingMotion.finish x) F) :=
  (keeperTask C hr p (carry x F)).mpr e

theorem taskAndClass (C : NNReal) (hr : Respects C) (s : Room)
    (e : ∀ p, src p → s.1.1 (pairKey p) = true)
    (F : JField) (p : V3) (h : src p) :
    servedAt C hr p (carry (ServingMotion.finish s) F) ∧
    Seeker.Return.cls C (carry (ServingMotion.finish s) F) ≠ (alignTwo C hr p).carrier := by
  refine ⟨useKeeper C hr p s F (e p h),?_⟩
  by_cases eq : p = site
  · subst p
    exact otherEntry (s := carry (ServingMotion.finish s) F) (q := north)
      (by decide) (e north (Or.inr (Or.inl rfl)))
  · exact otherEntry (s := carry (ServingMotion.finish s) F) (Ne.symm eq) (e site (Or.inl rfl))

theorem holds (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p cut ∧ servedAt C hr p close ∧
    Seeker.Return.cls C cut ≠ (alignTwo C hr p).carrier ∧
    Seeker.Return.cls C close ≠ (alignTwo C hr p).carrier := by
  let a := act (writer hub) (carry s2 (fly (left s2.1.2)))
  have e : ∀ v, src v → a.1.1 (pairKey v) = true := entries
  have u := taskAndClass C hr a e (fly s3.1.2) p h
  have v := taskAndClass C hr a e (right cut.1.2) p h
  exact ⟨Set.mem_singleton _,u.1,v.1,u.2,v.2⟩

theorem lastLap (x : Room) :
    Executes step Coupling.three x (carry x (right x.1.2)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem closing : step gTwo afterOne (.grid _ (.tick2 (0,0))) cut nextRoom ∧
    Executes step Coupling.three cut close :=
  ⟨⟨trivial,rfl⟩,lastLap cut⟩

end Seeker.Clock200
