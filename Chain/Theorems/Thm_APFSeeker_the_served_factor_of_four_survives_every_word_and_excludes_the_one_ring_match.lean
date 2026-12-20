/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_the_served_factor_of_four_survives_every_word_and_excludes_the_one_ring_match
title: The original flat writer leaves a multiple of four that excludes the exact one ring match after every native continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: The original flat writer leaves a multiple of four that excludes the exact one ring match after every native continuation. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_grid_test_of_the_two_orders_has_the_same_result_at_the_full_prefix_price
import Definitions.Def_APFSib_InStepWithOneRingTheRawJointRowCalibratedOnTheSecondWayIsTheOccupantsNumberAndTheFirstWaysOneRingAndTwoRings

set_option autoImplicit false

namespace Seeker.Way278

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open APFOne.CornerScalar APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField madeF madeFirstF madeSecondF zeroJ onlyAtJ gainPair)
open APFSib.MobiusOccupant.InStep (InStepOne)
open APFSib.MobiusOccupant.Calibration (scaleNum onePlusI)
open Seeker.Derivation (flatFinish)
open APFOne.TicksBeforePair (site)

/-- Local expansion of the way make, as in the compact 097 CornerScalar proof. -/
private theorem way (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field n F) = field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.cmul,TwoWays.gainFirst,
      TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

/-- Only an action identity. No assertion of executability at zero scale. -/
theorem action (n : ℤ × ℤ) {g h : Ctx} (f : Fr g h) (x : St g) :
    act f (state n x) = state n (act f x) := by
  cases f with
  | marks a f => cases f <;> rfl
  | knockBoth g => exact Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl
  | grid b f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (way n w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (joint n _)) = field n (onlyAtJ p p _)
      rw [CornerScalar.project,CornerScalar.localized]

theorem inherits (n : ℤ × ℤ) {g h : Ctx} (p : Word Fr g h) {x : St g} {y : St h}
    (e : Executes step p (state n x) y) : ∃ t : St h, y = state n t := by
  induction p with
  | nil => exact ⟨x, (show state n x = y from e).symm⟩
  | cons f p ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := e
    rw [action] at rest
    exact ih rest

theorem firstPart (q : Num4) :
    (scaleNum onePlusI (num (0,-4) q)).r = 4*(q.x + q.r) := by
  simp [scaleNum,APFSib.MobiusOccupant.RingsAsFields.placeNum,
    APFSib.MobiusOccupant.RingsAsFields.ringsOf,onePlusI,Zsqrtd.re_mul,num,TwoWays.cmul]
  ring

theorem mismatch {g : GCtx} (x : St (g,APFMark.Inside.twoModulators)) (p q : V3) :
    ¬ InStepOne g p q (state (0,-4) x) := by
  intro eq
  have e := congrArg Num4.r eq
  change (scaleNum onePlusI (num (0,-4) (x.1.2 p q).1)).r =
    APFMark.Inside.signZ ((APFMark.Inside.readsCell (APFMark.Inside.firstOf x.2)).2 3) at e
  rw [firstPart,APFMark.Inside.signZ] at e
  split at e <;> omega

/-- Even changing the continuation and the inspected address cannot supply R197
    after this original service. The initial field and exact calibration matter. -/
theorem afterService (m : Seeker.Contact.Memory) {s : Room}
    (hs : s.1 = (flatFinish m).1) {g : GCtx} (w : Word Fr gTwo (g,gTwo.2))
    {y : St (g,gTwo.2)} (e : Executes step w s y) (p q : V3) : ¬ InStepOne g p q y := by
  have initial : s = state (0,-4) ((TiedGrid.occ site,s.2) : Room) :=
    Prod.ext hs rfl
  rw [initial] at e
  obtain ⟨t,rfl⟩ := inherits _ _ e
  exact mismatch t p q

end Seeker.Way278
