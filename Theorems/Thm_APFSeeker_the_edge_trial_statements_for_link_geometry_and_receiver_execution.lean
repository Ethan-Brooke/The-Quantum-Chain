/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_edge_trial_statements_for_link_geometry_and_receiver_execution
title: Edge trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, EdgeTrial142.lean and its original source and build records.
statement: The complete original named history carries its task, asks the specified edge question with two native makes, and rereads the positive record on this trial.
-/
import Definitions.Def_APFSeeker_TheEdgeTrialForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.EdgeTrial142

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.TilingUnderH APFOccupant.LocalHalfTurn

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

open Seeker.Trial142 (served)

open Seeker.PlanarTrial142 (paid terminal pickKey catchKey)

open APFOne.OccupiedFlight (charge)

theorem geometry (A : ℤ → ℤ → ZMod 4) (hk : K (Rect616.planeTurns (Patterns139.links A) 0)) :
    A 0 2 + A 0 1 ≠ 0 ↔ edge (Patterns139.links A) := by
  have h := Rect616.horizontalIff _ 0 2 0 hk
  rw [Rect616.horizontalSum] at h
  simpa [edge,Rect616.xy,Patterns139.prescribed] using h

/-- The complete original named history carries its task, asks the specified edge
question with two native makes, and rereads the positive record on this trial. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : ℤ → ℤ → ZMod 4) (hk : K (Rect616.planeTurns (Patterns139.links A) 0)) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let w := PlanarTrial142.full k
    HeldGrid138.OriginalRun C hr b k ∧
      (∀ y, Executes stepQO w x y ↔ edge L ∧ y = terminal z) ∧
      charge w = paid ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5 * ε) ∧
      (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ edge L ∧ 5 ≤ cap C gTwo) ∧
      (edge L → Return.satisfies C hr ((terminal z).1.1,(terminal z).2) ∧
       (terminal z).1.1.1 pickKey = true ∧ (terminal z).1.1.1 catchKey = true ∧
       ∀ {h : Ctx} (v : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append v⟩ ↔
          (∃ t, Executes stepQO v (terminal z) t) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo) := by
  intro L x z w
  obtain ⟨service,_,_,_,_,_,run,keys,bill,ad,rest⟩ := PlanarTrial142.named C hc hr b k A
  have eq := geometry A hk
  exact ⟨service,fun y => (run y).trans (and_congr_left fun _ => eq),keys,bill,
    ad.trans (and_congr_left fun _ => eq),fun yes => rest (eq.mpr yes)⟩

end Seeker.EdgeTrial142
