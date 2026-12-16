/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_next_station_separates_into_the_old_station_and_all_other_sites_without_a_reset
title: Exact propagation of the preceding station, the whole wave, and the sum from all other sites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Exact propagation of the preceding station, the whole wave, and the sum from all other sites. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePreviousStationAndTheRestOfTheUncapturedWave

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

theorem climb (k : ℕ) (F : V3 → C2) :
    cRound (vertical k F) = vertical k (cRound F) := by
  funext q
  simp only [vertical,cRound,cTick,behind,ahead,
    show q.z-1-(index k:ℤ) = q.z-(index k:ℤ)-1 by omega,
    show q.z+1-(index k:ℤ) = q.z-(index k:ℤ)+1 by omega]

theorem slice (u : Bool) (k : ℕ) (p : V3) :
    atStation u k p = if p = station k then fromRow u k p else 0 := by
  by_cases e : p = station k
  · subst p
    simp [atStation,vertical,start,station,tip,site]
  have a : (⟨p.x,p.y,p.z-(index k:ℤ)⟩ : V3) ≠ site := by
    simp [V3.ext_iff,site,station,tip,sub_eq_zero] at e ⊢
    exact e
  simp [atStation,vertical,start,e,a]

theorem allAt (u : Bool) (k : ℕ) :
    fromRow u k (station k) = strength k • axis k (loadRow u) := by
  unfold fromRow land
  rw [alongRow]
  exact leadingPair _ _

theorem fromOne (u : Bool) (k : ℕ) :
    advanceSix k (atStation u k) =
      (2*I * strength k) • axis (k+1) (loadRow u) := by
  unfold advanceSix atStation
  rw [climb,climb]
  have a : (⟨(station (k+1)).x,(station (k+1)).y,
      (station (k+1)).z-(index k:ℤ)⟩ : V3) = tip (index 0) := by
    simp [station,index,tip,V3.ext_iff]
    omega
  unfold vertical
  rw [a]
  change wave _ (index 0) (tip (index 0)) = _
  rw [leadingPair,allAt]
  have t : (k+1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases h : k % 2 = 0 <;>
    apply Prod.ext <;> simp [strength,axis,t,h,Nat.choose,mul_assoc]

theorem fromAll (u : Bool) (k : ℕ) :
    advanceSix k (fromRow u k) = strength (k+1) • axis (k+1) (loadRow u) := by
  have e (j : ℕ) : fromRow u j = wave (loadRow u) (index j) := by
    funext p
    exact alongRow u (index j) p
  rw [← allAt]
  unfold advanceSix
  rw [e,e,show index (k+1) = index k + 1 + 1 by unfold index; omega]
  unfold wave
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem fromRest (u : Bool) (k : ℕ) :
    advanceSix k (elsewhere u k) =
      (strength (k+1) - 2*I * strength k) • axis (k+1) (loadRow u) := by
  have add (F G : V3 → C2) : cRound (F+G) = cRound F + cRound G := by
    unfold cRound
    rw [additiveTick,additiveTick,additiveTick]
  have a : advanceSix k (elsewhere u k) + advanceSix k (atStation u k) =
      advanceSix k (fromRow u k) := by
    unfold advanceSix
    rw [← Pi.add_apply,← add,← add,elsewhere,sub_add_cancel]
  rw [fromOne,fromAll] at a
  rw [sub_smul]
  exact eq_sub_of_add_eq a
end

end Seeker.Relay212
