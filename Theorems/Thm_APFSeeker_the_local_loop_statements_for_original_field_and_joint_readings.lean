/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_local_loop_statements_for_original_field_and_joint_readings
title: Local loop in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, LocalLoop141.lean and its original source and build records.
statement: No one fixed observation of the original initial and final rooms can decide even this one SameLoop query uniformly on the admitted, closed, K first-way links. The extended room explicitly retains the links.
-/
import Definitions.Def_APFSeeker_TheLocalLoopForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.LocalLoop141

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.TubesInSpace (closure)

open APFOne.TilingUnderH (K corner tubeArray the_tube_array_meets_K)

open APFOccupant.LocalHalfTurn

open APFOccupant.OneRound (shearedTiling)

open Seeker.Incidence139 (squareFlux)

open Seeker.TrialField140 (liftRoom)

open Seeker.ServedGeometry140 (room)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

theorem realize (S : Set Plane) : ∃ L : LinksQ, closure (squareFlux L) ∧ turned L = S := by
  obtain ⟨L,closed,pattern⟩ := Patterns139.everyPattern S
  refine ⟨L,closed,?_⟩
  ext p
  change squareFlux L 2 (p.1,p.2,0) ≠ 0 ↔ p ∈ S
  have off : squareFlux L 2 (p.1,p.2,0) = 0 ↔ p ∉ S := by
    simpa using (pattern 2 (p.1,p.2,0)).2
  classical
  exact ⟨fun hn => Classical.byContradiction fun no => hn (off.mpr no),
         fun yes z => (off.mp z) yes⟩

theorem topEdge :
    SameLoop (tubeArray (0,0)) (1,2) (0,2) ∧
    ¬ SameLoop shearedTiling (1,2) (0,2) := by
  constructor
  · exact (same_loop_in_the_tube_array 0 0 (1,2) (0,2)).mpr (by decide)
  · rintro ⟨⟨x,y⟩,hs,hp,hq⟩
    simp only [shearedTiling, Set.mem_ofPred_eq, corner] at hs hp hq
    omega

/-- Both first-way fields are presented to the same original named word. Their
    complete projected source and finish rooms agree. Their reached square sets,
    including their answer on the same adjacent pair of vertices, differ. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let z := Knock132.after k (afterService89 named83)
    HeldGrid138.OriginalRun C hr b k ∧ ∃ Lt Ls : LinksQ,
      closure (squareFlux Lt) ∧ closure (squareFlux Ls) ∧ serves C b k Lt ∧ serves C b k Ls ∧
      room (liftRoom Lt x) = room (liftRoom Ls x) ∧ room (liftRoom Lt z) = room (liftRoom Ls z) ∧
      let T := reachedTurns (liftRoom Lt z)
      let S := reachedTurns (liftRoom Ls z)
      T = tubeArray (0,0) ∧ S = shearedTiling ∧ K T ∧ K S ∧
      KeptByEachSquaresHalfTurn T ∧ ¬ KeptByEachSquaresHalfTurn S ∧
      SameLoop T (1,2) (0,2) ∧ ¬ SameLoop S (1,2) (0,2) := by
  intro x z
  obtain ⟨service,admission⟩ := TrialField140.named C hc hr b k
  obtain ⟨Lt,ct,ht⟩ := realize (tubeArray (0,0))
  obtain ⟨Ls,cs,hs⟩ := realize shearedTiling
  refine ⟨service,Lt,Ls,ct,cs,admission Lt,admission Ls,rfl,rfl,?_⟩
  change turned Lt = _ ∧ turned Ls = _ ∧ _
  have rt : reachedTurns (liftRoom Lt z) = tubeArray (0,0) := ht
  have rs : reachedTurns (liftRoom Ls z) = shearedTiling := hs
  refine ⟨ht,hs,?_⟩
  rw [rt,rs]
  exact ⟨the_tube_array_meets_K _,the_sheared_tiling_does_not_meet_the_local_condition.1,
    the_tube_array_meets_the_local_condition _,the_sheared_tiling_does_not_meet_the_local_condition.2,
    topEdge⟩

/-- No one fixed observation of the original initial and final rooms can decide
    even this one SameLoop query uniformly on the admitted, closed, K first-way
    links. The extended room explicitly retains the links. -/
theorem noRoomDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let z := Knock132.after k (afterService89 named83)
    ¬ ∃ d : St gTwo → St gTwo → Prop, ∀ L : LinksQ,
      closure (squareFlux L) → serves C b k L → K (reachedTurns (liftRoom L z)) →
      (d (room (liftRoom L x)) (room (liftRoom L z)) ↔
        SameLoop (reachedTurns (liftRoom L z)) (1,2) (0,2)) := by
  intro x z
  rintro ⟨d,reads⟩
  obtain ⟨_,Lt,Ls,ct,cs,atT,atS,src,fin,_,_,kt,ks,_,_,yes,no⟩ := named C hc hr b k
  have a := (reads Lt ct atT kt).2 yes
  exact no ((reads Ls cs atS ks).1 a)

end Seeker.LocalLoop141
