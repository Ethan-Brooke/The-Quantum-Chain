/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_four_tests_can_be_inserted_before_reset_without_changing_the_inlet_or_book
title: Each of the four raw offers succeeds exactly for its reached array before the first write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: Each of the four raw offers succeeds exactly for its reached array before the first write. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_successive_checks_execute_exactly_for_the_arrays_seen_on_the_original_held_marks
import Theorems.Thm_APFSeeker_one_reversal_on_the_actual_pair_forces_the_temporal_contrast_among_two_sample_linear_readings
import Definitions.Def_APFSeeker_ReadingFourCornersFromTwoObservedArraysAndTheirOrder

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

theorem expose (s : Room) (h : stable s) : exposed s := by
  unfold exposed
  intro A B third V y t v
  obtain ⟨hy,ey,ht,et⟩ := edge s h A B rfl rfl
  obtain ⟨hv,ev,_⟩ := edge t ht third V et.symm rfl
  refine ⟨(readIff A B s y h).mpr ⟨rfl,rfl,rfl⟩,hy,ey,
    Knock132.nativeRuns 1 y,ht,et,(readIff third V t v ht).mpr ⟨et.symm,rfl,rfl⟩,hv,ev,
    (serialIff A B third V s v h).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  intro X Y L M
  constructor
  · rintro ⟨out,e⟩
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := (serialIff X Y L M s out h).mp e
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨v,(serialIff A B third V s v h).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem tested (s : Room) (e : exposed s) :
    let A := joint s.2
    let y := finish A (twice A) s
    let t := nextCut A (twice A) s
    let B := joint y.2
    let third := joint t.2
    let V := joint (endCheck s).2
    Executes step (offerAll A) s (endCheck s) ∧ (endCheck s).1 = s.1 ∧
    changeAt A B = difference A ∧ changeAt third V = difference third ∧
    difference A ≠ 0 ∧ passThree A B third V difference ∧
    together A ≠ 0 ∧ ¬ passThree A B third V together ∧
    (∀ a b, passThree A B third V (blend a b) ↔ b = -a) := by
  obtain ⟨_,_,ey,_,_,et,_,_,ev,go,grid,_⟩ := e
  intro A y t B third V
  have p : B = twice A := ey
  have q : third = knockSecond (twice A) := et
  have r : V = twice (knockSecond (twice A)) := ev
  rw [p,q,r]
  exact ⟨go,grid,rfl,rfl,(nonzero s.2).1,three A,(nonzero s.2).2,
    fun k => blocked s.2 k.1,onlyDifference s.2⟩

end Seeker.Read246
