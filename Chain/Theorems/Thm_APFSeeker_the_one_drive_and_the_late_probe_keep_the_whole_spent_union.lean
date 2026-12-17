/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_one_drive_and_the_late_probe_keep_the_whole_spent_union
title: The identical drive runs at five or six addresses and a single late probe identifies the second home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The identical drive runs at five or six addresses and a single late probe identifies the second home. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_registered_sign_is_readable_until_a_common_success_spends_its_address
import Theorems.Thm_APFSeeker_a_first_positive_check_preserves_both_home_tasks_and_uses_no_new_key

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

theorem pathRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    let z := finish a tag m
    let w := path a tag
    let n : NNReal := if a then 5 else 6
    Executes step w x z ∧ Homes223.full C hr z ∧ charge w = used a ∧
    (∀ ε, bill86 ε w = n * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (used a ∪ charge u) ≤ cap C gTwo := by
  intro x z w n
  have ran : Executes step w x z :=
    (executes_append step (early a) (drive tag) x z).mpr
      ⟨cut a m,stageRun C hc hr b a m,driveRun a tag m⟩
  have cost : charge w = used a := (paid a tag).1
  have size : calibration gTwo (used a) = n := (paid a tag).2
  refine ⟨ran,(tasks C hr a tag m).2.2,cost,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [cost,size,mul_comm]
  · change ((∃ y, Executes step w x y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [cost,size,and_iff_right ⟨_,ran⟩]
  · intro t u
    rw [Close124.fitsAfter C w ran,cost]

theorem sixth (a : Bool) : used a ∪ {packetKey false} = spent := by
  cases a <;> simp [used,five,spent,Finset.insert_comm]

theorem late (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    let z := finish a tag m
    let v := probe a tag
    charge v = spent ∧ (∀ ε, bill86 ε v = 6 * ε) ∧
    (InClass C gTwo x ⟨gTwo,v⟩ ↔ Homes223.reading a tag < 0 ∧ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,v⟩ → Executes step v x z ∧ Homes223.full C hr z ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,v.append u⟩ ↔
        (∃ y, Executes step u z y) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro x z v
  obtain ⟨run,task,cost,_,_,future⟩ := pathRun C hc hr b a tag m
  have exactCost : charge v = spent := by
    change charge ((path a tag).append (asked false)) = spent
    rw [charge_append,cost,readCost,sixth]
  have ok := future (asked false)
  rw [opposite,readCost,sixth,Split146.size] at ok
  refine ⟨exactCost,?_,ok,?_⟩
  · intro ε
    change ε * calibration gTwo (charge v) = _
    rw [exactCost,Split146.size,mul_comm]
  · intro h
    have bitOn : z.1.1 (key false) = true :=
      (readIff false z).mp ((opposite a tag m).mpr (ok.mp h).1)
    have read (y : Room) (e : y.1.1 (key false) = true) : Executes step (asked false) y y :=
      ⟨y,⟨e,rfl⟩,rfl⟩
    have ran : Executes step v x z := (executes_append step (path a tag) (asked false) x z).mpr
      ⟨z,run,read z bitOn⟩
    refine ⟨ran,task,?_⟩
    intro t u
    rw [Close124.fitsAfter C v ran,exactCost]

end Seeker.First224
