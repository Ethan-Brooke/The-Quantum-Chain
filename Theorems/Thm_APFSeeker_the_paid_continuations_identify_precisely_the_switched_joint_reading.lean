/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_paid_continuations_identify_precisely_the_switched_joint_reading
title: Every continuation counts the service prefix and the five joint classes are exactly distinguished
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: Every continuation counts the service prefix and the five joint classes are exactly distinguished. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_unchanged_original_service_and_a_complete_reversible_paid_contact_have_three_keys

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
theorem admission {C : NNReal} {hr : Respects C} {s z : Room} {w : LocalWord}
    (h : paid C hr s w z) {k : Ctx} (q : Word Fr gTwo k) :
    InClass C gTwo s ⟨k,w.append q⟩ ↔ InClass C gTwo z ⟨k,q⟩ ∧
      calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo := by
  rw [h.2.2.2.2.2 q]
  constructor
  · rintro ⟨run,fit⟩
    have sub : resource gTwo ⟨k,q⟩ ⊆ keys ∪ resource gTwo ⟨k,q⟩ := Finset.subset_union_right
    exact ⟨⟨run,le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) fit⟩,fit⟩
  · exact fun t => ⟨t.1.1,t.2⟩

theorem exactFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y u v : D) :
    let s := start site e m
    (∀ (k : Ctx) (q : Word Fr gTwo k),
      InClass C gTwo s ⟨k,(path x y).append q⟩ ↔
      InClass C gTwo s ⟨k,(Chain097.history97 u v).append q⟩) ↔
      targetJoint x y = joint97 u v := by
  intro s
  have after := (original C hc hr e m x y).2.2.2.2.2.2.1
  have all (w z : D) (eq : targetJoint x y = joint97 w z)
      (k : Ctx) (q : Word Fr gTwo k) :
      InClass C gTwo s ⟨k,(path x y).append q⟩ ↔
      InClass C gTwo s ⟨k,(Chain097.history97 w z).append q⟩ := by
    have same := (realReading C x y w z).mpr eq
    have earlier := (original C hc hr e m w z).2.2.2.2.2.1
    rw [admission after q,admission earlier q,same]
  refine ⟨?_,all u v⟩
  intro comes
  let i := (target x y).1
  let j := (target x y).2
  have cell (l : Fin 18) :
      value ((packed97 i j).2 l) = value ((packed97 u v).2 l) := by
    apply Bool.eq_iff_iff.mpr
    rw [← (Chain097.nextUse97 C hc hr e m i j l).2.2.1,
      ← (Chain097.nextUse97 C hc hr e m u v l).2.2.1]
    exact (all i j rfl _ _).symm.trans (comes _ _)
  have same : bits97 i j = bits97 u v :=
    (Five097.packedBits97 i j).symm.trans
      ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans
        (Five097.packedBits97 u v))
  exact (Five097.packedClass97 i j u v).mp (congrArg raw97 same)

end Seeker.Persistence307
