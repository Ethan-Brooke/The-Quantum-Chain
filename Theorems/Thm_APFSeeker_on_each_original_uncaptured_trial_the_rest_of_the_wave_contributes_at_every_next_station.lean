/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_on_each_original_uncaptured_trial_the_rest_of_the_wave_contributes_at_every_next_station
title: Same unbroken continuation, exact early control, complete service, and nonzero exterior contribution in both rows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Same unbroken continuation, exact early control, complete service, and nonzero exterior contribution in both rows. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_gain_strictly_exceeds_the_isolated_station_contribution_at_every_step
import Theorems.Thm_APFSeeker_the_next_station_separates_into_the_old_station_and_all_other_sites_without_a_reset

set_option autoImplicit false
namespace Seeker.Relay212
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
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem alive (u : Bool) (k : ℕ) : axis k (loadRow u) ≠ 0 := by
  by_cases h : k % 2 = 0 <;> cases u <;>
    simp [axis,h,loadRow,selectRow,toC,origin]

theorem essential (u : Bool) (k : ℕ) :
    elsewhere u k (station k) = 0 ∧
    (∀ p, p ≠ station k → elsewhere u k p = fromRow u k p) ∧
    advanceSix k (elsewhere u k) ≠ 0 ∧
    advanceSix k (atStation u k) ≠ fromRow u (k+1) (station (k+1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [elsewhere,slice]
  · intro p hp
    simp [elsewhere,slice,hp]
  · rw [fromRest]
    exact smul_ne_zero (sub_ne_zero.mpr (unequal k)) (alive _ _)
  intro e
  rw [fromOne,allAt] at e
  have h := smul_ne_zero (sub_ne_zero.mpr (unequal k)) (alive u (k+1))
  rw [sub_smul,e,sub_self] at h
  exact h rfl

theorem commonCut (k : ℕ) :
    nextFront (index k) =
      (nextFront (2*k)).append (Relay211.firstFour.append Relay211.nextTwo) ∧
    Executes step Relay211.firstFour (here k) (intermediate k) ∧
    Executes step Relay211.nextTwo (intermediate k) (land k) ∧
    ∀ s, runFiltered k s = (nextFront (2*k)).append
      ((Relay211.firstFour.append (Word.single (filterAt k s))).append Relay211.nextTwo) := by
  have f : room101 2 (here k) = land k := Orbit101.roomAdd101 (2*k) 2 served
  refine ⟨?_,(Relay211.cut (here k)).2.1,f ▸ (Relay211.cut (here k)).2.2.1,fun _ => rfl⟩
  rw [← (Relay211.cut (here k)).1]
  simp only [nextFront,index,Relay211.outbound,laps101,Word.append_assoc]
  rfl

theorem extension (k : ℕ) :
    nextFront (index (k+1)) = (nextFront (index k)).append Relay211.outbound := by
  have eq := congrArg (fun j => (nextFront j).append Relay211.outbound)
    (show 2*(k+1) = index k by unfold index; omega)
  exact (commonCut (k+1)).1.trans
    ((congrArg (fun w => (nextFront (2*(k+1))).append w)
      (Relay211.cut served).1.symm).trans eq)

theorem continueRun (k : ℕ) :
    Executes step Relay211.outbound (land k) (land (k+1)) := by
  have eq : room101 2 (land k) = land (k+1) :=
    (Orbit101.roomAdd101 (index k) 2 served).trans
      (congrArg (fun j => room101 j served)
        (show index k + 2 = index (k+1) by unfold index; omega))
  exact Eq.mp (congrArg (Executes step Relay211.outbound (land k)) eq)
    (lapRun101 2 (land k))

theorem unbroken (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront (index k)) (land k) ∧
    nextFront (index (k+1)) = (nextFront (index k)).append Relay211.outbound ∧
    Executes step Relay211.outbound (land k) (land (k+1)) ∧ charge Relay211.outbound = ∅ ∧
    Complete C hr b (nextFront (index (k+1))) (land (k+1)) ∧
    (∀ u, advanceSix k (elsewhere u k) ≠ 0 ∧
      fromRow u (k+1) (station (k+1)) = strength (k+1) • axis (k+1) (loadRow u)) ∧
    (∀ u t, ((k:ℂ)+2) • measured u (k+1) t =
      (2 * I * (2*(k:ℂ)+3)) • (measured u k (t-1) + measured u k (t+1))) := by
  have p := intact C hc hr b (index k)
  exact ⟨p.1,p.2.1,p.2.2.1,extension k,continueRun k,lapCharge101 2,
    (intact C hc hr b (index (k+1))).2.2.1,
    fun u => ⟨(essential u k).2.2.1,allAt u (k+1)⟩,fun u t => prediction u k t⟩

theorem baseCase (s : Bool) :
    filtered 0 s = Relay211.changeFlight s ∧ test 0 = Relay211.probeWord ∧
    arrived 0 s = Relay211.afterEast s ∧ land 0 = room101 2 served := ⟨rfl,rfl,rfl,rfl⟩
end

end Seeker.Relay212
