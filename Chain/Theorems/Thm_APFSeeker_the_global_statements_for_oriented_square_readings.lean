/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_global_statements_for_oriented_square_readings
title: Global in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Global143.lean and its original source and build records.
statement: The same actual service and detector succeed for both H3 alternatives.
-/
import Definitions.Def_APFSeeker_TheGlobalForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Global143

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139

/-- Signed-flux homogeneity (H3) survives reversal of every square's orientation. -/
theorem reversal {f : Fin 3 → Place → ZMod 4} (h : H3 f) :
    H3 (fun n c => -f n c) := by
  intro p q
  obtain ⟨r,t,keep,moves⟩ := h p q
  refine ⟨r,t,?_,moves⟩
  intro n c
  change -f _ _ = _ * (-f n c)
  rw [keep n c, mul_neg]

theorem counts (neg : Bool) : squareFlux (links neg) =
    fun n c => if neg then -tubeFlux n c else tubeFlux n c := by
  funext n ⟨x,y,z⟩
  rw [links, Patterns139.prescribed]
  cases neg <;> by_cases hn : n = 2 <;> by_cases hx : x % 2 = 0 <;>
    by_cases hy : y % 2 = 0 <;> simp [hn,hx,hy,pattern,tubeFlux,Geometry142.pattern]

theorem geometry (neg : Bool) : H3 (squareFlux (links neg)) ∧
    K3 (squareFlux (links neg)) ∧ closure (squareFlux (links neg)) ∧
    (∀ z : ℤ, Flank142.alike (Rect616.planeTurns (links neg) z)) := by
  have support (z : ℤ) : Rect616.planeTurns (links neg) z = tubeArray (0,0) := by
    have one : (1 : ZMod 4) ≠ 0 := by decide
    ext ⟨x,y⟩
    change squareFlux (links neg) 2 (x,y,z) ≠ 0 ↔ _
    rw [counts]
    cases neg <;> by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
      simp [tubeFlux,tubeArray,hx,hy,one] <;> omega
  have coverage (z : ℤ) : K (Rect616.planeTurns (links neg) z) :=
    support z ▸ the_tube_array_meets_K _
  refine ⟨?_,Models142.spatialK _ (coverage 0),Patterns139.closed _,?_⟩
  · rw [counts]
    cases neg
    · exact the_tube_form_meets_H3
    · exact reversal the_tube_form_meets_H3
  · intro z
    exact (Flank142.tube _ (coverage z)).mp ⟨(0,0),support z⟩

/-- The one-column defect from Square143 does fail signed homogeneity. -/
theorem oneColumnFails : ¬ H3 (squareFlux (Square143.links true)) := by
  intro h
  obtain ⟨hk,hc,_,_⟩ := Square143.geometry true
  have odd : squareFlux (Square143.links true) 2 (0,2,0) = 3 :=
    (Square143.square true 0).trans (by decide)
  obtain ⟨_,_,step,_⟩ := the_counts_repeat_on_the_diagonal_steps _ hk hc h 0 2 0 (Or.inr odd)
  have eq := step (0,2,0)
  have bad : (1 : ZMod 4) = 3 := by
    change squareFlux (Square143.links true) 2 (2,4,0) = _ at eq
    rw [odd,Square143.links, Patterns139.prescribed] at eq
    exact eq
  exact (by decide : ¬ (1 : ZMod 4) = 3) bad

open APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Pair083 (named83)

open Seeker.PlanarTrial142 (full terminal pickKey catchKey paid)

/-- The same actual service and detector succeed for both H3 alternatives. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b neg : Bool) (k : Fin 2) :
    let x := liftRoom (links neg) (start site b named83)
    let y := terminal (liftRoom (links neg) (served k))
    H3 (squareFlux (links neg)) ∧ squareFlux (links neg) 2 (0,2,3) = Square143.sign neg ∧
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO (full k) x y ∧
    InClassQO C gTwo x ⟨gTwo,full k⟩ ∧ (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    Return.satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 pickKey = true ∧ y.1.1.1 catchKey = true ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
      (∃ t, Executes stepQO u y t) ∧ calibration gTwo (paid ∪ APFOne.OccupiedFlight.charge u) ≤ cap C gTwo := by
  intro x y
  obtain ⟨original,_,_,_,_,_,exec,_,bill,admission,rest⟩ := PlanarTrial142.named C hc hr b k (pattern neg)
  have live : pattern neg 0 2 + pattern neg 0 1 ≠ 0 := by cases neg <;> decide
  obtain ⟨task,pick,catchBit,future⟩ := rest live
  refine ⟨(geometry neg).1,?_,original,(exec y).mpr ⟨live,rfl⟩,
    admission.mpr ⟨live,budget⟩,bill,task,pick,catchBit,future⟩
  rw [links,Patterns139.prescribed]
  cases neg <;> decide

end Seeker.Global143
