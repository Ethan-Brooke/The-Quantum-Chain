/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 147
name: APFSeeker_the_service_geometry_statements_for_horizontal_strip_reading
title: Service geometry in the horizontal strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 147, ServiceGeometry147.lean and its original source and build records.
statement: The full receiver history from its original launch, for either preparation and either ring. Two positive entries coexist with both defects at the finish.
-/
import Definitions.Def_APFSeeker_TheServiceGeometryForHorizontalStripReading

set_option autoImplicit false

namespace Seeker.ServiceGeometry147

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper1.Continuation Seeker.Incidence139 Seeker.PlanarTrial142

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Pair083 (named83)

theorem sameGuard :
    omitted 0 2 = Geometry142.pattern false 0 2 ∧
    omitted 0 1 = Geometry142.pattern false 0 1 ∧
    omitted 0 2 + omitted 0 1 ≠ 0 := by decide +kernel

theorem support (x y z : ℤ) :
    (x,y) ∈ Rect616.planeTurns (Patterns139.links omitted) z ↔
      (x,y) ∈ tubeArray (0,0) ∧ (x,y) ≠ (0,0) := by
  change squareFlux _ 2 (x,y,z) ≠ 0 ↔ _
  rw [Patterns139.prescribed]
  simp [omitted, Geometry142.pattern, tubeArray, ite_eq_right_iff]
  tauto

/-- A vertex is covered precisely when it is not a corner of the omitted face. -/
theorem coverage (v : ℤ × ℤ) (z : ℤ) :
    (∃ s ∈ Rect616.planeTurns (Patterns139.links omitted) z, corner v s) ↔
      ¬ corner v (0,0) := by
  obtain ⟨s, ⟨mem, atVertex⟩, unique⟩ := the_tube_array_meets_K (0,0) v
  have origin : ((0,0) : ℤ × ℤ) ∈ tubeArray (0,0) := by simp [tubeArray]
  constructor
  · rintro ⟨⟨x,y⟩, turned, atFace⟩ atOrigin
    obtain ⟨inTube, other⟩ := (support x y z).mp turned
    exact other ((unique _ ⟨inTube,atFace⟩).trans (unique _ ⟨origin,atOrigin⟩).symm)
  · intro outside
    exact ⟨s, (support s.1 s.2 z).mpr ⟨mem, fun eq => outside (eq ▸ atVertex)⟩, atVertex⟩

/-- The site immediately below the detected square has no incident turned
face of any orientation, and the opposite-flank condition fails there. -/
theorem defects :
    closure (squareFlux (Patterns139.links omitted)) ∧
    (∀ z : ℤ, ¬ ∃ n s, squareFlux (Patterns139.links omitted) n s ≠ 0 ∧
      corner3 (0,1,z) n s) ∧
    ¬ Flank142.alike (Rect616.planeTurns (Patterns139.links omitted) 0) := by
  refine ⟨Patterns139.closed omitted, ?_, ?_⟩
  · rintro z ⟨n,⟨x,y,h⟩,hot,hc⟩
    have normal : n = 2 := by
      by_contra h
      simp [Patterns139.prescribed, h] at hot
    subst n
    have planar : (x,y) ∈ Rect616.planeTurns (Patterns139.links omitted) h := hot
    have atFace : corner (0,1) (x,y) := hc.2
    exact ((coverage (0,1) h).mp ⟨(x,y),planar,atFace⟩) (by simp [corner])
  · intro same
    have above := (support 0 2 0).mpr (by norm_num [tubeArray])
    have missing : ((0,1) : ℤ × ℤ) ∉ Rect616.planeTurns (Patterns139.links omitted) 0 := by
      rw [support]; norm_num [tubeArray]
    have below : ((0,0) : ℤ × ℤ) ∉ Rect616.planeTurns (Patterns139.links omitted) 0 := by
      simp [support]
    exact below ((same 0 1 missing).1.mpr above)

/-- The full receiver history from its original launch, for either preparation
and either ring. Two positive entries coexist with both defects at the finish. -/
theorem sameTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    let L := Patterns139.links omitted
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let y := terminal z
    let w := full k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO w x y ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    Return.satisfies C hr (y.1.1,y.2) ∧
    y.1.1.1 pickKey = true ∧ y.1.1.1 catchKey = true ∧
    OccupiedFlight.charge w = paid ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5 * ε) ∧
    closure (squareFlux y.1.2.1) ∧
    (∀ h : ℤ, ¬ ∃ n s, squareFlux y.1.2.1 n s ≠ 0 ∧ corner3 (0,1,h) n s) ∧
    ¬ Flank142.alike (Rect616.planeTurns y.1.2.1 0) ∧
    ∀ {h : Ctx} (v : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append v⟩ ↔
      (∃ t, Executes stepQO v y t) ∧ calibration gTwo (paid ∪ OccupiedFlight.charge v) ≤ cap C gTwo := by
  intro L x z y w
  obtain ⟨original, serviceRun, serviceAdmission, _, _, _, runs, spent, bill, admission, finish⟩ :=
    PlanarTrial142.named C hc hr b k omitted
  have positive := sameGuard.2.2
  have run := (runs y).mpr ⟨positive,rfl⟩
  obtain ⟨task,pick,catchBit,future⟩ := finish positive
  have fixedLinks : y.1.2.1 = L := congrArg Prod.fst (Origin142.keepsLinks w run)
  refine ⟨original,serviceRun,serviceAdmission,run,admission.mpr ⟨positive,budget⟩,
    task,pick,catchBit,spent,bill,?_,?_,?_,future⟩
  all_goals rw [fixedLinks]
  · exact defects.1
  · exact defects.2.1
  · exact defects.2.2

end Seeker.ServiceGeometry147
