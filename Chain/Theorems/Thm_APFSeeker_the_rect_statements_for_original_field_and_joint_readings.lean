/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_rect_statements_for_original_field_and_joint_readings
title: Rect in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Rect616.lean and its original source and build records.
statement: Both lifts of the original execution. The rectangle is evaluated on the native extended field retained at the actual finish.
-/
import Definitions.Def_APFSeeker_TheRectForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Rect616

open APFOne APFOne.Quarter APFOccupant.LocalHalfTurn

open APFOne.TilingUnderH (K corner tubeArray)

open APFOne.TubesInSpace (closure)

open APFOne.SibsFluxClosure (loopCount)

open APFPaper6.MarkGrid (ahead)

open Seeker.Incidence139 (squareFlux)

open Seeker.LocalLoop141 (Plane reachedTurns serves)

open Seeker.TrialField140 (liftRoom)

open Seeker.ServedGeometry140 (room)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

theorem horizontalSum (L : LinksQ) (x y z : ℤ) :
    horizontal L x y z = xy L x y z + xy L x (y-1) z := by
  simp [horizontal,xy,squareFlux,APFOne.SibsFluxClosure.loopCount,ahead]
  abel

theorem verticalSum (L : LinksQ) (x y z : ℤ) :
    vertical L x y z = xy L x y z + xy L (x-1) y z := by
  simp [vertical,xy,squareFlux,APFOne.SibsFluxClosure.loopCount,ahead]
  abel

private theorem atMostOne {a b : ZMod 4} (exclusive : a ≠ 0 → b ≠ 0 → False) :
    a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb,ha]
    · exact (exclusive ha hb).elim

private theorem uniqueAt {S : Set Plane} (hk : K S) {p a b : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (pa : corner p a) (pb : corner p b) : a = b := by
  obtain ⟨_,_,uniq⟩ := hk p
  exact (uniq a ⟨ha,pa⟩).trans (uniq b ⟨hb,pb⟩).symm

theorem horizontalIff (L : LinksQ) (x y z : ℤ) (hk : K (planeTurns L z)) :
    horizontal L x y z ≠ 0 ↔ SameLoop (planeTurns L z) (x,y) (x+1,y) := by
  rw [horizontalSum,EdgePairs141.horizontalSource]
  apply atMostOne
  intro ha hb
  have h := uniqueAt hk (p := (x,y)) (a := (x,y)) (b := (x,y-1))
    ha hb (by simp [corner]) (by simp [corner])
  have e := congrArg Prod.snd h
  dsimp at e
  omega

theorem verticalIff (L : LinksQ) (x y z : ℤ) (hk : K (planeTurns L z)) :
    vertical L x y z ≠ 0 ↔ SameLoop (planeTurns L z) (x,y) (x,y+1) := by
  rw [verticalSum,EdgePairs141.verticalSource]
  apply atMostOne
  intro ha hb
  have h := uniqueAt hk (p := (x,y)) (a := (x,y)) (b := (x-1,y))
    ha hb (by simp [corner]) (by simp [corner])
  have e := congrArg Prod.fst h
  dsimp at e
  omega

theorem halfTurnIff (L : LinksQ) (z : ℤ) (hk : K (planeTurns L z)) :
    KeptByEachSquaresHalfTurn (planeTurns L z) ↔ agrees L z := by
  rw [EdgePairs141.underK _ hk]
  constructor
  · intro h x y
    simpa only [horizontalIff L _ _ z hk,verticalIff L _ _ z hk,
      EdgePairs141.east,EdgePairs141.north,EdgePairs141.far]
      using (show _ from h (x,y))
  · intro h p
    rcases p with ⟨x,y⟩
    simpa only [horizontalIff L _ _ z hk,verticalIff L _ _ z hk,
      EdgePairs141.east,EdgePairs141.north,EdgePairs141.far] using h x y

theorem tubeIff (L : LinksQ) (z : ℤ) (hk : K (planeTurns L z)) :
    (∃ c, planeTurns L z = tubeArray c) ↔ agrees L z :=
  (the_local_half_turns_hold_just_where_the_world_is_a_tube_array _ hk).symm.trans
    (halfTurnIff L z hk)

private theorem revSame {S : Set Plane} {a b : Plane} :
    SameLoop S a b ↔ SameLoop S b a := by
  constructor <;> rintro ⟨s,hs,ha,hb⟩ <;> exact ⟨s,hs,hb,ha⟩

/-- Both lifts of the original execution. The rectangle is evaluated on the
    native extended field retained at the actual finish. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let z := Knock132.after k (afterService89 named83)
    HeldGrid138.OriginalRun C hr b k ∧ ∃ Lt Ls : LinksQ,
      closure (squareFlux Lt) ∧ closure (squareFlux Ls) ∧ serves C b k Lt ∧ serves C b k Ls ∧
      room (liftRoom Lt x) = room (liftRoom Ls x) ∧ room (liftRoom Lt z) = room (liftRoom Ls z) ∧
      K (reachedTurns (liftRoom Lt z)) ∧ K (reachedTurns (liftRoom Ls z)) ∧
      horizontal (liftRoom Lt z).1.2.1 0 2 0 ≠ 0 ∧ horizontal (liftRoom Ls z).1.2.1 0 2 0 = 0 ∧
      agrees (liftRoom Lt z).1.2.1 0 ∧ ¬ agrees (liftRoom Ls z).1.2.1 0 := by
  intro x z
  obtain ⟨run,Lt,Ls,ct,cs,ft,fs,xEq,zEq,_,_,kt,ks,pt,ps,yes,no⟩ :=
    LocalLoop141.named C hc hr b k
  refine ⟨run,Lt,Ls,ct,cs,ft,fs,xEq,zEq,kt,ks,?_,?_,(halfTurnIff _ _ kt).mp pt,?_⟩
  · exact (horizontalIff _ 0 2 0 kt).mpr (revSame.mp yes)
  · by_contra hz
    exact no (revSame.mp ((horizontalIff _ 0 2 0 ks).mp hz))
  · exact fun h => ps ((halfTurnIff _ _ ks).mpr h)

end Seeker.Rect616
