/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_positive_first_way_preparation_supplies_two_nonzero_quadratures_at_the_original_writer
title: A positive first-way making supplies two nonzero quadratures at the original pair writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on original execution, Paper 5 Supplement v7.33 on joint input, original product launch, and the native tick and first-side making on a pair of fields.
status: Both literal original launch fields and one chosen preword in the supplied flat world.
statement: The first make is open and the opposed pair writer gains a nonzero two-quadrature field. The full keeper retains that field. The positive first side and the prescribed second-side selector at home give 128.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOriginalPrewriteWordAtThePositiveFirstWaySite
import Theorems.Thm_APFSeeker_the_tube_corner_at_one_hundred_twenty_eight_requires_two_signed_components
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)

namespace Seeker.Pre128

private theorem localizedPair (a b : Num4) :
    onlyAtJ site site (TwoWays.pairOf a b) =
      pairF (MarkGrid.onlyAt site a) (MarkGrid.onlyAt site b) := by
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = site <;>
    simp [onlyAtJ, pairF, MarkGrid.onlyAt, hp, hq, TwoWays.pairOf, TwoWays.cmul, zeroJ]

theorem firstOpen128 (b : Bool) (m : Memory) :
    runs make (atMake b m) := by
  change openFirstAt site1 true _
  refine ⟨site, ?_⟩
  change (tickFirst 1 (onlyAtJ site site (FirstPairRecord.rawJoint b)) site1 site).1 ≠ ⟨0,0,0,0⟩
  cases b <;> decide +kernel

private theorem preField (b : Bool) (m : Memory) :
    (prepared b m).1.2 =
      tickFirst 0 (tickFirst 2 (tickFirst 1 (tickFirst 0 (tickFirst 2
        (madeFirstF site1 true (tickFirst 1 (onlyAtJ site site (FirstPairRecord.rawJoint b)))))))) := by
  simp only [prepared, atMake, t0, t1, t2, make, APFOne.act, TiedGrid.act, TiedGrid.made,
    madeF, FirstPairRecord.start, Fin.reduceAdd]

private theorem serviceField (b : Bool) (m : Memory) :
    (atPair b m).1.2 = tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
      (tickSecond 1 (prepared b m).1.2))))) := rfl

theorem pairValue128 (b : Bool) (m : Memory) :
    gainPair false ((atPair b m).1.2 site site) =
      (⟨0,0,-8,if b then -8 else 8⟩, ⟨8,if b then -8 else 8,0,0⟩) := by
  rw [serviceField,preField]
  cases b <;> simp only [FirstPairRecord.rawJoint, Bool.false_eq_true, ↓reduceIte,
    localizedPair, the_rule_for_the_first_way_carries_a_pair_as_a_pair,
    the_rule_for_the_second_way_carries_a_pair_as_a_pair,
    a_making_by_the_first_way_on_a_pair_of_fields] <;> decide +kernel

theorem pairOpen128 (b : Bool) (m : Memory) :
    runs (writer site) (atPair b m) := by
  change gainPair false ((atPair b m).1.2 site site) ≠ zeroJ
  rw [pairValue128]
  cases b <;> decide

theorem writtenField128 (b : Bool) (m : Memory) :
    (written b m).1.2 = onlyAtJ site site
      (⟨0,0,-8,if b then -8 else 8⟩, ⟨8,if b then -8 else 8,0,0⟩) := by
  change onlyAtJ site site (gainPair false _) = _
  rw [pairValue128]

theorem finishedField128 (b : Bool) (m : Memory) :
    (finished b m).1.2 = onlyAtJ site site
      (⟨0,0,-8,if b then -8 else 8⟩, ⟨8,if b then -8 else 8,0,0⟩) :=
  writtenField128 b m

theorem homeScore128 (b : Bool) (m : Memory) :
    Seeker.Corner126.score ((finished b m).1.2 site site) true (TubeJoint.ctxSideAt site 2) = 128 := by
  rw [finishedField128, onlyAtJ, if_pos ⟨rfl, rfl⟩]
  cases b <;> decide

theorem controlInput128 (b : Bool) (m : Memory) :
    (prepared b m).1.2 site site = if b then (⟨-2,2,2,-2⟩,⟨2,2,-2,-2⟩)
      else (⟨-2,-2,-2,-2⟩,⟨-2,2,-2,2⟩) := by
  rw [preField]
  cases b <;> simp only [FirstPairRecord.rawJoint, Bool.false_eq_true, ↓reduceIte,
    localizedPair, the_rule_for_the_first_way_carries_a_pair_as_a_pair,
    a_making_by_the_first_way_on_a_pair_of_fields] <;> decide +kernel

open APFOne.TwoPlaces APFOne.WithTheLink APFSib.Place Matrix Complex

/-- This first-way preparation gives 128 natively on both branches, but its own
supplied (0,2) tube reading differs on each. -/
theorem controlTube128 (b : Bool) (m : Memory) :
    jointWeightAt2 TubeForm.tubeFormLinks site site 0 2 ((prepared b m).1.2 site site) =
      if b then 256 else 0 := by
  change Complex.normSq (toC (TubeJoint.runSecond TubeForm.tubeFormLinks (TubeJoint.wordsAt site 2)
    (onlyAtJ site site ((prepared b m).1.2 site site)) site site)
    (ix true, ix (TubeJoint.ctxSideAt site 2))) = _
  rw [Seeker.Corner126.complexReading, controlInput128]
  cases b <;> norm_cast

end Seeker.Pre128
