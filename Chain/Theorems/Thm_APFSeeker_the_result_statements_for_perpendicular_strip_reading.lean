/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_result_statements_for_perpendicular_strip_reading
title: Result in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Result148.lean and its original source and build records.
statement: On a fully covered but misaligned input the receiver writes and rereads a positive record. The bypass from the very same cut serves the same task with its detector blank.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_bypass_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_strip_control_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Result148

open APFPaper1.Continuation APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open APFOne.OccupiedFlight (charge)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Receiver148

open Seeker.Incidence139 Seeker.Rect616

open Seeker.StripRead147 (pattern)

open Seeker.Patterns139 (links)

/-- Under single-square coverage the actually executed word tests whether the two sites
share a loop. Capacity belongs to the entire history from the original preparation. -/
theorem sharedEdge (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : ℤ → ℤ → ZMod 4) (hk : K (planeTurns (links A) 0)) :
    let x := liftRoom (links A) (start site b Pair083.named83)
    InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ SameLoop (planeTurns (links A) 0) (2,0) (2,1) ∧
      5 ≤ cap C gTwo := by
  intro x
  obtain ⟨_,_,_,_,_,_,_,_,_,adm,_⟩ := Trial148.named C hc hr b k A
  exact adm.trans (and_congr_left (fun _ => verticalIff (links A) 2 0 0 hk))

/-- On a fully covered but misaligned input the receiver writes and rereads a positive
record. The bypass from the very same cut serves the same task with its detector blank. -/
theorem positiveAndOptional (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    let A := pattern StripControl148.remoteShift
    let L := links A
    let x := liftRoom L (start site b Pair083.named83)
    let z := liftRoom L (served k)
    let w := full k
    let u := Bypass148.whole k
    let y := Bypass148.advance (cut z)
    K3 (squareFlux L) ∧ closure (squareFlux L) ∧ ¬Flank142.alike (planeTurns L 0) ∧
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO ((Knock132.wholeWord k).append toCut) x (cut z) ∧
    Executes stepQO w x (finish z) ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧ (finish z).1.1.1 detectorKey = true ∧
    Executes stepQO u x y ∧ InClassQO C gTwo x ⟨gTwo,u⟩ ∧
    Return.satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 detectorKey = false ∧
    (∀ ε : NNReal, Price086.bill86 ε w = 5*ε ∧ Price086.bill86 ε u = 4*ε) := by
  intro A L x z w u y
  obtain ⟨cover,closed,one,fails⟩ := StripControl148.positiveMisaligned
  have positive : vertical L 2 0 0 ≠ 0 := by rw [show vertical L 2 0 0 = 1 from one]; decide
  obtain ⟨original,serves,serviceAdm,early,_,_,run,_,bill,adm,finishData⟩ := Trial148.named C hc hr b k A
  obtain ⟨task,_,hit,_⟩ := finishData positive
  obtain ⟨_,_,_,_,_,bypass,bypassTask,_,blank,_,bypassBill,bypassAdm,_⟩ :=
    Bypass148.named C hc hr b k L (Trial148.pickupRuns L k)
  have four : (4 : NNReal) ≤ cap C gTwo := le_trans (by norm_num : (4 : NNReal) ≤ 5) budget
  exact ⟨cover,closed,fails,original,serves,serviceAdm,early,(run _).mpr ⟨positive,rfl⟩,
    adm.mpr ⟨positive,budget⟩,task,hit,bypass,bypassAdm.mpr four,bypassTask,blank,
    fun ε => ⟨bill ε,bypassBill ε⟩⟩

theorem shiftedAtDetector (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let A := pattern StripRead147.oneShift
    let x := liftRoom (links A) (start site b Pair083.named83)
    ¬ (∃ y, Executes stepQO (full k) x y) ∧
    (InClassQO C gTwo x ⟨gTwo,Bypass148.whole k⟩ ↔ 4 ≤ cap C gTwo) := by
  intro A x
  obtain ⟨_,_,_,_,_,_,run,_⟩ := Trial148.named C hc hr b k A
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bypassAdm,_⟩ :=
    Bypass148.named C hc hr b k (links A) (Trial148.pickupRuns _ k)
  refine ⟨?_,bypassAdm⟩
  rintro ⟨y, hy⟩
  exact ((run _).mp hy).1 StripRead147.verticalControl.2.1

end Seeker.Result148
