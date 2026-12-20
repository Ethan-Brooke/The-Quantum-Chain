/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_same_four_actual_members_admit_two_pairings_whose_new_readings_cannot_be_added_consistently
title: The obstruction survives arbitrary processing of a whole individual member before addition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The obstruction survives arbitrary processing of a whole individual member before addition. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_even_four_of_the_reached_answers_exclude_every_additive_lift_to_two_gaussian_numbers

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

theorem regroup :
    (testedAt97 a a ++ testedAt97 a c).Perm (testedAt97 c b ++ testedAt97 c d) := by
  rw [Kin097.testedList97,Kin097.testedList97,Kin097.testedList97,Kin097.testedList97]
  let f := fun x y => toN (state x,state y)
  change [f b a,f c b,f b c,f c d].Perm [f c b,f b c,f c d,f b a]
  exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ((List.Perm.swap _ _ _).trans
    (List.Perm.cons _ (List.Perm.swap _ _ []))))

theorem companions (y : D) : targetJoint c y = targetJoint a y := by
  change joint97 (target c y).1 (target c y).2 = joint97 (target a y).1 (target a y).2
  exact (Groups097.phaseClass97 _ _ _ _).mpr
    ((by decide : ∀ z : D, group97 (target c z).1 = group97 (target a z).1 ∧
      (group97 (target c z).1 = false ∨ (target c z).2 = (target a z).2)) y)

theorem noRegroup (f : FamilyN 2 → Vec 2)
    (ok : ∀ x y, JtSum [f (testedAt97 x y)] = targetJoint x y) :
    f (testedAt97 a a) + f (testedAt97 a c) ≠
      f (testedAt97 c b) + f (testedAt97 c d) := by
  let g := fun y : D => if group97 y then f (testedAt97 a y) else f (testedAt97 c y)
  have valid (y : D) : JtSum [g y] = targetJoint a y := by
    unfold g
    split
    · exact ok a y
    · exact (ok c y).trans (companions y)
  exact obstruct g valid

theorem noMembers (f : (Fin 2 → APFPaper5.K1.SideAndRing.St) → Vec 2) :
    ¬ ∀ x y, JtSum ((testedAt97 x y).map f) = targetJoint x y := by
  intro ok
  have ans (x y : D) :
      JtSum [((testedAt97 x y).map f).sum] = targetJoint x y := by
    rw [←ok x y]
    apply (jtSum_eq_iff _ _).mpr
    exact ⟨1,by rw [one_smul,List.sum_singleton]⟩
  apply noRegroup (fun u => (u.map f).sum) ans
  simpa only [List.map_append,List.sum_append] using (regroup.map f).sum_eq

end Seeker.Persistence307
