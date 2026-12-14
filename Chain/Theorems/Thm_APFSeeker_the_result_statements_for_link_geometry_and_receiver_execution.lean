/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_result_statements_for_link_geometry_and_receiver_execution
title: Result in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Result142.lean and its original source and build records.
statement: Even a successful and fully paid reading occurs at a square whose opposite flanks differ. The same failure persists at the actual receiver finish.
-/
import Theorems.Thm_APFSeeker_the_edge_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_world_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_four_faces_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_origin_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_positive_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_vertical_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Result142

open APFPaper1.Continuation APFOne APFOne.Quarter APFOne.TubesInSpace

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (served)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

open Seeker.PlanarTrial142 (paid terminal pickKey catchKey)

open APFOne.OccupiedFlight (charge)

/-- The actual local test at the named receiver for arbitrary native links with
unique spatial incidence and a horizontal face at the queried pivot. -/
theorem physicalEdge (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (L : LinksQ) (hk : K3 (Incidence139.squareFlux L)) (pivot : Spatial142.covered L) :
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let w := PlanarTrial142.full k
    HeldGrid138.OriginalRun C hr b k ∧
      (∀ y, Executes stepQO w x y ↔ EdgeTrial142.edge L ∧ y = terminal z) ∧
      charge w = paid ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5 * ε) ∧
      (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ EdgeTrial142.edge L ∧ 5 ≤ cap C gTwo) ∧
      (EdgeTrial142.edge L → Return.satisfies C hr ((terminal z).1.1,(terminal z).2) ∧
       (terminal z).1.1.1 pickKey = true ∧ (terminal z).1.1.1 catchKey = true ∧
       ∀ {h : Ctx} (v : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append v⟩ ↔
          (∃ t, Executes stepQO v (terminal z) t) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo) := by
  intro x z w
  obtain ⟨service,_,_,_,_,_,run,keys,bill,ad,rest⟩ := WorldTrial142.named C hc hr b k L
  have eq := Spatial142.readsEdge L hk pivot
  exact ⟨service,fun y => (run y).trans (and_congr_left fun _ => eq),keys,bill,
    ad.trans (and_congr_left fun _ => eq),fun yes => rest (eq.mpr yes)⟩

/-- The two realizations both meet spatial incidence, carry the original service
and use the very same word. The tube arm is admitted at effective capacity five and above. -/
theorem controls (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (shear : Bool) :
    let L := Geometry142.link shear
    let x := liftRoom L (start site b named83)
    HeldGrid138.OriginalRun C hr b k ∧
      K3 (Incidence139.squareFlux L) ∧ closure (Incidence139.squareFlux L) ∧
      (InClassQO C gTwo x ⟨gTwo,PlanarTrial142.full k⟩ ↔ shear = false ∧ 5 ≤ cap C gTwo) := by
  intro L x
  have shape := Geometry142.top shear
  have plane : APFOne.TilingUnderH.K (Rect616.planeTurns L 0) := shape.1
  have spatial := Models142.spatialK (Geometry142.pattern shear) plane
  have cover : Spatial142.covered L := (plane (0,2)).exists
  obtain ⟨service,_,_,_,ad,_⟩ := physicalEdge C hc hr b k L spatial cover
  have side : EdgeTrial142.edge L ↔ shear = false := by
    apply Iff.trans _ shape.2
    constructor <;> rintro ⟨s,hs,hp,hq⟩ <;> exact ⟨s,hs,hq,hp⟩
  exact ⟨service,spatial,(Geometry142.realized shear).1,ad.trans (and_congr_left fun _ => side)⟩

/-- At sufficient capacity the exact failure of horizontal-edge fidelity on K3
is a nonzero transverse face in this particular physical circuit. -/
theorem faithful (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) (L : LinksQ) (hk : K3 (Incidence139.squareFlux L)) :
    (InClassQO C gTwo (liftRoom L (start site b named83)) ⟨gTwo,PlanarTrial142.full k⟩ ↔
      EdgeTrial142.edge L) ↔ ¬ Spatial142.sideFaces L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ad,_⟩ := WorldTrial142.named C hc hr b k L
  rw [ad, and_iff_left budget]
  exact Spatial142.faithfulIff L hk

/-- Even a successful and fully paid reading occurs at a square whose opposite
flanks differ. The same failure persists at the actual receiver finish. -/
theorem positiveUnequal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    let L := Positive142.links
    let x := liftRoom L (start site b named83)
    let y := terminal (liftRoom L (served k))
    let w := PlanarTrial142.full k
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO w x y ∧
      InClassQO C gTwo x ⟨gTwo,w⟩ ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
      Return.satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 catchKey = true ∧
      ¬ Flank142.alike (Rect616.planeTurns y.1.2.1 0) := by
  intro L x y w
  obtain ⟨hk,_,plane,lit,unequal⟩ := Positive142.result
  have edge := (EdgeTrial142.geometry Positive142.pattern plane).mp lit
  obtain ⟨orig,exec,_,bill,ad,rest⟩ := physicalEdge C hc hr b k L hk (plane (0,2)).exists
  have run := (exec y).mpr ⟨edge,rfl⟩
  obtain ⟨task,_,bit,_⟩ := rest edge
  have fixedLinks : y.1.2.1 = L := congrArg Prod.fst (Origin142.keepsLinks w run)
  exact ⟨orig,run,ad.mpr ⟨edge,budget⟩,bill,task,bit,fixedLinks.symm ▸ unequal⟩

end Seeker.Result142
