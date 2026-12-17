/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_each_fourth_tick_side_opens_the_same_dark_entry_with_opposite_signs
title: The native entry is dark with both inputs present and has opposite amplitudes on the two filtered trials
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The native entry is dark with both inputs present and has opposite amplitudes on the two filtered trials. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFourthTickInterventionAndTheCommonRemoteDetector

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFPaper6.TwoWaysGrid (madeSecondF)
open APFPaper6.TwoWays (gainSecond)

theorem eastValue : (middle served).1.2 site east = (⟨0,-4,4,0⟩,⟨-4,0,0,4⟩) := by
  change fourth served.1.2 site east = _
  rw [ground]
  exact liveBoth.1

theorem intervention (s : Bool) : Executes step (changeFlight s) served (afterEast s) := by
  refine (executes_append step _ _ _ _).mpr ⟨atEast s,?_,?_⟩
  · refine (executes_append step _ _ _ _).mpr ⟨_,(cut served).2.1,_,⟨?_,rfl⟩,rfl⟩
    change ∃ p, TwoWays.secondOpen s ((middle served).1.2 p east)
    refine ⟨site,?_⟩
    rw [eastValue]
    cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen]
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem dark : (room101 2 served).1.2 site far = (⟨8,0,0,0⟩,⟨0,0,-8,0⟩) := by
  rw [fieldAtSix]
  exact liveBoth.2

theorem oneOpen (s : Bool) : (afterEast s).1.2 site far =
    (⟨0,0,0,if s then -4 else 4⟩,⟨0,0,-4,0⟩) := by
  change onward (madeSecondF east s (middle served).1.2) site far = _
  have lt : behind 2 (behind 0 far) ≠ east := by decide
  have rt : behind 2 (ahead 0 far) = east := rfl
  have l : ahead 2 (behind 0 far) ≠ east := by decide
  have r : ahead 2 (ahead 0 far) ≠ east := by decide
  cases s <;> norm_num [onward,tickSecond,tickField,relay,madeSecondF,lt,rt,l,r,eastValue,
    gainSecond,MarkWorld.partOn,zeroJ]

theorem signedSum :
    let x := ((afterEast true).1.2 site far).1
    let y := ((afterEast false).1.2 site far).1
    let z := ((room101 2 served).1.2 site far).1
    x.z ≠ 0 ∧ y.z ≠ 0 ∧ x.z + y.z = z.z ∧ z.z = 0 := by
  dsimp only
  rw [oneOpen,oneOpen,dark]
  decide

theorem necessary (x : Room) : (∃ z, Executes step probeWord x z) →
    TwoWays.firstOpen true (gainSecond false (x.1.2 site far)) := by
  · rintro ⟨z,a⟩
    obtain ⟨_,⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩,_,⟨h,_⟩,_⟩ :=
      (executes_append step _ _ _ _).mp a
    change ∃ q, TwoWays.firstOpen true (madeSecondF far false x.1.2 site q) at h
    obtain ⟨q,h⟩ := h
    by_cases e : q = far
    · simpa only [madeSecondF,e,if_true] using h
    simp [madeSecondF,e,TwoWays.firstOpen,zeroJ] at h

theorem sufficient (x : Room) (h : TwoWays.firstOpen true (gainSecond false (x.1.2 site far))) :
    Executes step probeWord x (found x) := by
  refine (executes_append step _ _ _ _).mpr ⟨act (stopSide false) x,
    ⟨_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩,⟨_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩⟩
  · change ∃ p, TwoWays.secondOpen false (x.1.2 p far)
    refine ⟨site,Or.inl ?_⟩
    simp [TwoWays.firstOpen,gainSecond,MarkWorld.partOn] at h
    simp [MarkWorld.SideOpen]
    tauto
  · change Function.update x.1.1 (TiedGrid.wayRec false (0,0) far false) true
      (TiedGrid.wayRec false (0,0) far false) = true
    exact Function.update_self _ _ _
  · change ∃ q, TwoWays.firstOpen true (madeSecondF far false x.1.2 site q)
    exact ⟨far,by simpa only [madeSecondF,if_true] using h⟩
  · change Function.update (act (stopSide false) x).1.1 (TiedGrid.wayRec true (0,0) site true)
      true (TiedGrid.wayRec true (0,0) site true) = true
    exact Function.update_self _ _ _
end

end Seeker.Relay211
