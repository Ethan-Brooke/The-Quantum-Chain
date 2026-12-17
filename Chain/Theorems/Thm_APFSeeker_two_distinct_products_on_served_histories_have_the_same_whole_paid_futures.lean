/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_two_distinct_products_on_served_histories_have_the_same_whole_paid_futures
title: The unturned and turned products differ in both coordinates but agree on every paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The unturned and turned products differ in both coordinates but agree on every paid future. The assembly is mathematical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_two_mark_knocks_leave_the_grid_unturned_at_the_identical_price

set_option autoImplicit false

namespace Seeker.Sheets224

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


open Seeker.First224
open Seeker.Homes223 (retag restore spectator)

theorem testControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool)
    (m : Memory) :
    let x := FirstPairRecord.start site b m
    let s := witness a tag m
    let w := control a tag
    let n : NNReal := if a then 5 else 6
    Executes step w x s ∧ Homes223.full C hr s ∧ charge w = used a ∧
    (∀ ε, bill86 ε w = n * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ y, Executes step u s y) ∧ calibration gTwo (used a ∪ charge u) ≤ cap C gTwo := by
  intro x s w n
  obtain ⟨ran,cost⟩ := controlRun C hc hr b a tag m
  have phys : Return.cls C (finish a tag m) = Return.cls C s := by
    rw [finish,sameMarks]
    exact CornerScalar.physical C (0,1) (by decide) s
  have met : Homes223.full C hr s := by
    intro p hp t ht
    rw [← phys]
    exact (tasks C hr a tag m).2.2 p hp t ht
  refine ⟨ran,met,cost,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (control a tag)) = _
    rw [cost,(paid a tag).2,mul_comm]
  · change ((∃ z, Executes step (control a tag) x z) ∧
      calibration gTwo (charge (control a tag)) ≤ _) ↔ _
    rw [cost,(paid a tag).2,and_iff_right ⟨_,ran⟩]
  · intro t u
    rw [Close124.fitsAfter C (control a tag) ran,cost]

theorem comparePaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool)
    (m : Memory) {t : Ctx} (u : Word Fr gTwo t) :
    let x := FirstPairRecord.start site b m
    InClass C gTwo x ⟨t,(path a tag).append u⟩ ↔
    InClass C gTwo x ⟨t,(control a tag).append u⟩ := by
  intro x
  exact ((pathRun C hc hr b a tag m).2.2.2.2.2 u).trans
    ((and_congr_left fun _ => allWords u a tag m).trans
      ((testControl C hc hr b a tag m).2.2.2.2.2 u).symm)

theorem twoProducts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool)
    (fits : (if a then 5 else 6 : NNReal) ≤ cap C gTwo) :
    let x := FirstPairRecord.start site b named83
    let s := witness a tag named83
    let z := finish a tag named83
    InClass C gTwo x ⟨gTwo,control a tag⟩ ∧ InClass C gTwo x ⟨gTwo,path a tag⟩ ∧
    s.1.1 = z.1.1 ∧ s.2 = z.2 ∧
    headValue s = productReading (pairM ⟨32,0⟩ ⟨1,0⟩) ∧
    headValue z = productReading (knockFirst (pairM ⟨32,0⟩ ⟨1,0⟩)) ∧
    headValue z = productReading (knockSecond (pairM ⟨32,0⟩ ⟨1,0⟩)) ∧
    Return.cls C s = Return.cls C z ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(path a tag).append u⟩ ↔
      InClass C gTwo x ⟨t,(control a tag).append u⟩ := by
  intro x s z
  obtain ⟨h,k⟩ := distinct a tag named83
  refine ⟨(testControl C hc hr b a tag named83).2.2.2.2.1.mpr fits,
    (pathRun C hc hr b a tag named83).2.2.2.2.1.mpr fits,
    rfl,rfl,h.trans ?_,k.trans ?_,k.trans ?_,?_,fun u => comparePaid C hc hr b a tag named83 u⟩
  · rfl
  · rfl
  · rfl
  · unfold z finish
    rw [sameMarks]
    exact (CornerScalar.physical C (0,1) (by decide) s).symm

/-- Even allowing all the physical classes' information, neither signed coordinate descends. -/
theorem noPart (C : NNReal) (a tag : Bool) (m : Memory) (part : GaussianInt → ℤ)
    (different : part ⟨32,0⟩ ≠ part ⟨0,32⟩) :
    ¬ ∃ D : Room → ℤ, (∀ s z, Return.cls C s = Return.cls C z → D s = D z) ∧
      D (witness a tag m) = part (headValue (witness a tag m)) ∧
      D (finish a tag m) = part (headValue (finish a tag m)) := by
  rintro ⟨D,respects,pre,post⟩
  have eq : Return.cls C (finish a tag m) = Return.cls C (witness a tag m) := by
    rw [finish,sameMarks]
    exact CornerScalar.physical C (0,1) (by decide) _
  have h := respects _ _ eq.symm
  rw [pre,post,(distinct a tag m).1,(distinct a tag m).2] at h
  exact different h

end Seeker.Sheets224
