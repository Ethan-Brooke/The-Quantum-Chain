/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_actual_frontier_packet_supplies_the_direct_two_place_corner_weights
title: The original positive make supplies the held joint and its four direct two-place weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28 and the original named fourth-address make.
status: Arithmetic on the actual received packet after the named original onward history.
statement: At the first position the flight remains at its original site. The successful make leaves the whole grid localized at this site and the chosen second position. The direct two-place weights on the actual joint are 16, 0, 16 and 0.
note: This evaluates the two-place readings on the actual field. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TwoWaysAtTwoPlacesUnderTheTubeFormTheJointsWeightsThereAndTheActionsThere
import Theorems.Thm_APFSeeker_the_incoming_field_selects_the_fourth_address_record_on_the_original_served_trial

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.TwoPlaces (jointWeightAt2)
open Seeker.Dispatch (Room)
open Seeker.Contact (Memory)
open Seeker.Derivation (flatFinish zeroGain)
open Seeker.Reuse116 (finish depth)
open Seeker.Orbit101 (room101)
open Seeker.Radius102 (test elapsed)

namespace Seeker.Corners124

private theorem offStep (F : JField) (k : Fin 3) (p : V3) (off : ∀ q, F p q = zeroJ) :
    ∀ q, tickSecond k F p q = zeroJ := by
  intro q
  simp [tickSecond,MarkGrid.tickField,off,zeroJ,MarkWorld.relay]

private theorem offLap (m : Memory) (p : V3) (h : p ≠ site) (n : ℕ) :
    ∀ q, (room101 n (flatFinish m)).1.2 p q = zeroJ := by
  induction n with
  | zero =>
    intro q
    change CornerScalar.joint zeroGain (onlyAtJ site site TwoWays.singlet p q) = zeroJ
    rw [onlyAtJ,if_neg (fun e => h e.1)]
    rfl
  | succ n ih =>
    rw [Orbit101.roomSucc101]
    exact offStep _ 0 p (offStep _ 2 p (offStep _ 1 p ih))

theorem onlyFirstSite (m : Memory) (b : Bool) (p : V3) (h : p ≠ site) (q : V3) :
    (finish b .onward (flatFinish m)).1.2 p q = zeroJ := by
  have field : (finish b .onward (flatFinish m)).1.2 =
      (room101 (Order102.previous102 b + 1 + 1) (flatFinish m)).1.2 := by cases b <;> rfl
  rw [field]
  exact offLap m p h _ q

/-- Same physical make, with no independent request for localization or preparation. -/
theorem prepared (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ Lineage092.served92 C hr base) (b : Bool) (q : V3)
    (high : Coupling.height q = elapsed (depth b .onward) .first) {z : Room}
    (made : Executes step (test .first q) (finish b .onward (flatFinish m)) z) :
    (finish b .onward (flatFinish m)).1.2 site q = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) ∧
    z.1.2 = onlyAtJ site q (⟨4,0,0,0⟩,⟨0,4,0,0⟩) := by
  obtain ⟨⟨p,live⟩,rfl⟩ := (Record119.writeIff q _ _).mp made
  have atSite : p = site := by
    by_contra h
    rw [onlyFirstSite m b p h q] at live
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at live
  subst p
  have atJoint := Field121.frontierJoint C hr base m hy b q high site live
  refine ⟨atJoint,?_⟩
  funext u v
  change TwoWaysGrid.madeSecondF q true (finish b .onward (flatFinish m)).1.2 u v = _
  by_cases hv : v = q
  · subst v
    by_cases hu : u = site
    · subst u
      rw [TwoWaysGrid.madeSecondF,if_pos rfl,atJoint,onlyAtJ,if_pos ⟨rfl,rfl⟩]
      rfl
    · rw [TwoWaysGrid.madeSecondF,if_pos rfl,onlyFirstSite m b u hu q,onlyAtJ,if_neg (fun e => hu e.1)]
      rfl
  · simp [TwoWaysGrid.madeSecondF,onlyAtJ,hv]

/-- For the two direct contexts on each side the tube words have empty interiors. The links drop out. -/
theorem direct (L : Quarter.LinksQ) (p q : V3) (a b : Bool) (J : TwoWays.Joint2) :
    jointWeightAt2 L p q (if a then 0 else 1) (if b then 0 else 1) J =
      Complex.normSq (APFSib.Place.toC J (APFSib.Place.ix a,APFSib.Place.ix b)) := by
  cases a <;> cases b <;>
    simp [jointWeightAt2,TubeJoint.wordsAt,TubeJoint.runFirst,TubeJoint.runSecond,
      TubeJoint.ctxSideAt,onlyAtJ]

theorem directWeights (L : Quarter.LinksQ) (p q : V3) (a b : Bool) :
    jointWeightAt2 L p q (if a then 0 else 1) (if b then 0 else 1)
      (⟨4,0,0,0⟩,⟨0,4,0,0⟩) = if b then 16 else 0 := by
  rw [direct]
  cases a <;> cases b <;> norm_num [APFSib.Place.toC,APFSib.Place.ix,APFSib.Place.cpart,
    Complex.normSq_apply]

/-- The two places on the actual hit are distinct, and the direct-weight table is evaluated
on the post-make field itself. These numerical equalities introduce no word or resource charge. -/
theorem capturedWeights (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ Lineage092.served92 C hr base) (b : Bool) (q : V3)
    (high : Coupling.height q = elapsed (depth b .onward) .first) {z : Room}
    (made : Executes step (test .first q) (finish b .onward (flatFinish m)) z) :
    site ≠ q ∧ ∀ (L : Quarter.LinksQ) (s t : Bool),
      jointWeightAt2 L site q (if s then 0 else 1) (if t then 0 else 1) (z.1.2 site q) =
        if t then 16 else 0 := by
  have whole := (prepared C hr base m hy b q high made).2
  constructor
  · rintro rfl
    cases b <;> norm_num [Coupling.height,site,elapsed,depth,Order102.previous102,Radius102.phaseTicks] at high
  · intro L s t
    have cell : z.1.2 site q = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) := by rw [whole]; simp [onlyAtJ]
    rw [cell,directWeights]

end Seeker.Corners124
