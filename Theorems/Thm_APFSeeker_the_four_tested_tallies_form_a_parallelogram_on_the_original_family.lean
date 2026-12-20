/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_four_tested_tallies_form_a_parallelogram_on_the_original_family
title: The four physical settings used by the obstruction have identical opposite sums as integer counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The four physical settings used by the obstruction have identical opposite sums as integer counts. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReversibleSwitchAtTheFiveOriginalJointFinishes

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

open Seeker.RingTest (state)

private theorem sourceTwo (y : D) :
    source a y = waysN (toN (state b,state y)) + waysN (toN (state c,state (J y))) := by
  unfold source
  rw [Kin097.testedList97]
  simp only [tallyN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem equalTotals : source a a + source a c = source a b + source a d := by
  rw [sourceTwo,sourceTwo,sourceTwo,sourceTwo]
  funext ⟨i,x⟩
  fin_cases i
  · rfl
  · let f := fun y : D => waysN (toN (state b,state y)) (1,x)
    change f a + f b + (f c + f d) = f b + f c + (f d + f a)
    ac_rfl

theorem orderOfSums (x y : D) :
    (sum97 x y) 0 = (if group97 x then -2 else 0) := rfl

theorem targetValues :
    sum97 (target a a).1 (target a a).2 0 = 0 ∧
    sum97 (target a b).1 (target a b).2 0 = -2 ∧
    sum97 (target a c).1 (target a c).2 0 = -2 ∧
    sum97 (target a d).1 (target a d).2 0 = -2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Seeker.Persistence307
