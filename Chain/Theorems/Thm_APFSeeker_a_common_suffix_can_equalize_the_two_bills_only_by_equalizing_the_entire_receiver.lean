/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_a_common_suffix_can_equalize_the_two_bills_only_by_equalizing_the_entire_receiver
title: A common successful suffix has equal total charges exactly when its two complete endpoints agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: A common successful suffix has equal total charges exactly when its two complete endpoints agree. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_one_drive_and_the_late_probe_keep_the_whole_spent_union

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem totals {t : Ctx} (w : Word Fr gTwo t) (tag : Bool) :
    charge ((path false tag).append w) =
      insert (packetKey false) (charge ((path true tag).append w)) := by
  rw [charge_append,charge_append,(paid false tag).1,(paid true tag).1]
  simp [used,five,spent,Finset.insert_comm,Finset.insert_union]

theorem fresh {t : Ctx} (w : Word Fr gTwo t) (tag : Bool) :
    packetKey false ∈ charge ((path true tag).append w) ↔ packetKey false ∈ charge w := by
  have absent : packetKey false ∉ used true := by
    change packetKey false ∉ insert (packetKey true) (insert extra keys)
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  rw [charge_append,(paid true tag).1,Finset.mem_union,or_iff_right absent]

theorem priceOfDifference {t : Ctx} (w : Word Fr gTwo t) (tag : Bool) (m : Memory)
    {p q : St t} (e : Executes step w (finish true tag m) p)
    (d : Executes step w (finish false tag m) q) :
    let l := charge ((path true tag).append w)
    let r := charge ((path false tag).append w)
    (p = q ↔ l = r) ∧
    (p = q ↔ calibration gTwo l = calibration gTwo r) ∧
    (p ≠ q → calibration gTwo r = calibration gTwo l + 1) := by
  intro l r
  have add : r = insert (packetKey false) l := totals w tag
  have eq : p = q ↔ packetKey false ∈ l := (sharp w tag m e d).2.trans (fresh w tag).symm
  have union : p = q ↔ l = r := by
    rw [eq,add]
    exact ⟨fun h => (Finset.insert_eq_of_mem h).symm,
      fun h => by have hh := Finset.mem_insert_self (packetKey false) l; rwa [← h] at hh⟩
  have more (h : p ≠ q) : calibration gTwo r = calibration gTwo l + 1 := by
    rw [add]
    change (((insert (packetKey false) l).card : Nat) : NNReal) = (l.card : NNReal) + 1
    rw [Finset.card_insert_of_notMem (mt eq.mpr h)]
    norm_num
  refine ⟨union,⟨fun h => congrArg (calibration gTwo) (union.mp h),?_⟩,more⟩
  intro same
  by_contra ne
  have bad := more ne
  rw [← same] at bad
  exact (ne_of_lt (lt_add_one (calibration gTwo l))) bad

theorem paidHistories (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b tag : Bool)
    {t : Ctx} (w : Word Fr gTwo t) :
    let x := FirstPairRecord.start site b named83
    let v := fun a => (path a tag).append w
    InClass C gTwo x ⟨t,v true⟩ → InClass C gTwo x ⟨t,v false⟩ →
    ∃ p q, Executes step (v true) x p ∧ Executes step (v false) x q ∧
      sameExcept p q ∧ (p = q ↔ packetKey false ∈ charge w) ∧
      (p = q ↔ calibration gTwo (charge (v true)) = calibration gTwo (charge (v false))) ∧
      (p ≠ q → calibration gTwo (charge (v false)) =
        calibration gTwo (charge (v true)) + 1) := by
  intro x v good other
  obtain ⟨u,_,_,_,_,uf⟩ := pathRun C hc hr b true tag named83
  obtain ⟨z,_,_,_,_,zf⟩ := pathRun C hc hr b false tag named83
  obtain ⟨p,hp⟩ := ((uf w).mp good).1
  obtain ⟨q,hq⟩ := ((zf w).mp other).1
  exact ⟨p,q,(executes_append step _ _ _ _).mpr ⟨_,u,hp⟩,
    (executes_append step _ _ _ _).mpr ⟨_,z,hq⟩,(sharp w tag named83 hp hq).1,
    (sharp w tag named83 hp hq).2,(priceOfDifference w tag named83 hp hq).2⟩

end Seeker.First224
