/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_contact_exchanges_two_paid_classes_and_fixes_the_other_three
title: The actual contact agrees with the indicated original finish and is separated by the old cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The actual contact agrees with the indicated original finish and is separated by the old cells. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_five_answer_switch_is_a_native_hold_and_its_own_reverse_on_every_original_profile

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

open Seeker.Families090 (cellTest90)

theorem form (x y : D) :
    contact (finish x y) = flatFinish (change (packed97 x y)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem valued (x y : D) : agrees (contact (finish x y)) (targetRoom x y) := by
  rw [form]
  refine ⟨rfl,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro j
    unfold targetRoom finish
    change value ((flatFinish (change (packed97 x y))).2.2 (show Fin 18 from j)) =
      value ((flatFinish (packed97 (target x y).1 (target x y).2)).2.2 (show Fin 18 from j))
    rw [Service097.off97,Service097.off97]
    have valid : ∀ u v : D, ∀ i : Fin 18,
        value ((change (packed97 u v)).2 i) =
        value ((packed97 (target u v).1 (target u v).2).2 i) := by decide +kernel
    exact valid x y j

theorem recovered (C : NNReal) (x y : D) :
    InClass C gTwo (contact (finish x y)) = InClass C gTwo (targetRoom x y) :=
  agree_gives_same_profile C _ _ (valued x y)

theorem realReading (C : NNReal) (x y z w : D) :
    InClass C gTwo (contact (finish x y)) = InClass C gTwo (finish z w) ↔
      targetJoint x y = joint97 z w := by
  rw [recovered]
  let u := (target x y).1
  let v := (target x y).2
  change InClass C gTwo (finish u v) = InClass C gTwo (finish z w) ↔ joint97 u v = _
  constructor
  · intro eq
    have cell (j : Fin 18) :
        value ((packed97 u v).2 j) = value ((packed97 z w).2 j) := by
      apply Bool.eq_iff_iff.mpr
      rw [← Service097.reads97 C,← Service097.reads97 C]
      exact iff_of_eq (congrFun eq ⟨gTwo,cellTest90 j⟩)
    have same : bits97 u v = bits97 z w :=
      (Five097.packedBits97 u v).symm.trans
        ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans
          (Five097.packedBits97 z w))
    exact (Five097.packedClass97 u v z w).mp (congrArg raw97 same)
  · intro same
    exact congrArg (InClass C gTwo) ((Original097.boundary97 u v z w).2.mpr same)

end Seeker.Persistence307
