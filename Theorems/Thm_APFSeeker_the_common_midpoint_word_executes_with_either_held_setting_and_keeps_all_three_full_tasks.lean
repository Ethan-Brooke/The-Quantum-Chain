/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_the_common_midpoint_word_executes_with_either_held_setting_and_keeps_all_three_full_tasks
title: The original service and all three carried families survive the interventions and the common field operations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: The original service and all three carried families survive the interventions and the common field operations. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_native_rings_are_prepared_and_knocked_at_the_same_arrival_on_the_old_keys

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

open APFMark.Inside (sideAt)
open APFMark.Inside (twoModulators)

theorem carryTask (C : NNReal) (hr : Respects C) (p : V3) (x y : Room)
    (same : y.1 = x.1) (drawn : ∀ i, value (y.2.1 i) = true)
    (met : servedAt C hr p x) : servedAt C hr p y := by
  intro d hd
  have known := met d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
  change a.val x = true at known
  change a.val y = true
  rcases Finset.mem_insert.mp ha with e | rest
  · subst a
    change y.1.1 _ = true
    rw [same]
    exact known
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rest
    change sideAt twoModulators.dims twoModulators.content i y.2 = true
    simp only [sideAt,drawn,Bool.true_or]

theorem atEveryCut (C : NNReal) (hr : Respects C) (a : Pair) (b : Option Bool)
    (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p (arrival b) ∧ servedAt C hr p (prepared a (arrival b)) ∧
    servedAt C hr p (after 0 (prepared a (arrival b))) ∧
    servedAt C hr p (struck a (arrival b)) ∧
    servedAt C hr p (struck a (finishAt (near b))) ∧
    servedAt C hr p (struck a registered) := by
  have v : servedAt C hr p (arrival b) := onSource C hr p h _
  have d := (setPair a (arrival b)).2
  have keep (x : Room) (e : servedAt C hr p x) : servedAt C hr p (struck a x) :=
    carryTask C hr p x _ rfl (intervenes a x).2.2.2.2.2.1 e
  refine ⟨Set.mem_singleton _,v,carryTask C hr p (arrival b) _ rfl d v,
    carryTask C hr p (arrival b) _ rfl ?_ v,keep _ v,keep _ (allTasks C hr _ p h),
    keep _ (completeTasks C hr p h)⟩
  rw [Prepare150.ownAfter]
  exact d

theorem gather (a : Pair) (b : Option Bool) :
    Executes step combine (struck a (arrival b)) (struck a (finishAt (near b))) := by
  have t := fromColumn (wave b) (-64) (near b) (atMiddle b)
  have ne := (twoGuards (wave b) (-64) (near b) (atMiddle b)).1.mpr (Or.inl (by decide))
  have r := (collectOf (struck a (arrival b))).mpr ne
  have eq : madePairF middle false (bring (wave b)) = kept (near b) := by
    rw [madePairF,t]
    simp [kept,stripe]
  change Executes step combine _ (updated (struck a (arrival b)) midKey
    (sendBack (madePairF middle false (bring (wave b))))) at r
  rw [eq] at r
  exact r

theorem sense (a : Pair) :
    Executes step detect (struck a (finishAt 96)) (struck a registered) := by
  have live : gainPair true (returned 96 hub hub) ≠ zeroJ := (signalIff none).mpr rfl
  have eq : madePairF hub true (returned 96) = onlyAtJ hub hub (answerAt 96) := by
    have q : returned 96 hub hub = answerAt 96 := (returnedSquare none).1
    rw [madePairF,q]
    rfl
  exact ⟨struck a registered,⟨live,Prod.ext (Prod.ext rfl eq.symm) rfl⟩,
    struck a registered,⟨outAfter,rfl⟩,rfl⟩

theorem response (a : Pair) (b : Option Bool) :
    (∃ y, Executes step detect (struck a (finishAt (near b))) y) ↔ b = none := by
  constructor
  · rintro ⟨_,_,⟨run,_⟩,_⟩
    exact (signalIff b).mp run
  · rintro rfl
    exact ⟨_,sense a⟩

end Seeker.Mass207
