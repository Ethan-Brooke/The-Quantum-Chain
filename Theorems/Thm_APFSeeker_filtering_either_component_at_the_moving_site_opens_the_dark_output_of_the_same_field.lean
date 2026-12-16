/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_filtering_either_component_at_the_moving_site_opens_the_dark_output_of_the_same_field
title: Actual two-tick arrival of a filtered side and the untouched dark control at every prescribed distance
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Actual two-tick arrival of a filtered side and the untouched dark control at every prescribed distance. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_pair_of_makes_detects_exactly_the_selected_nonzero_field_entry
import Theorems.Thm_APFSeeker_the_two_nonzero_inputs_cancel_at_every_station_with_an_exact_ratio_to_the_live_entry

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

open APFPaper6.TwoWaysGrid (madeSecondF)
open APFPaper6.TwoWays (gainSecond)

theorem routed (k : ℕ) (s : Bool) :
    entry k (arrived k s) = if s then (parts k).1 else I * (parts k).2 := by
  have rt : behind 2 (ahead 0 (station k)) = eastAt k := by
    simp [station,tip,behind,ahead,eastAt,index,V3.ext_iff]
    omega
  have r : ahead 2 (ahead 0 (station k)) ≠ eastAt k := by
    simp [station,tip,ahead,eastAt,index,V3.ext_iff]
  let F := (intermediate k).1.2
  change (toC (selectRow (arm k) (Relay211.onward
    (madeSecondF (eastAt k) s F) site (station k)))).2 = _
  unfold parts
  change _ = if s then (toC (selectRow (arm k) (F site (eastAt k)))).1
    else I*(toC (selectRow (arm k) (F site (eastAt k)))).2
  cases s <;> cases arm k <;>
    simp [Relay211.onward,tickSecond,tickField,relay,madeSecondF,rt,r,
      gainSecond,MarkWorld.partOn,zeroJ,toC,selectRow,mul_add,← mul_assoc] <;> ring_nf <;> rw [I_sq] <;> ring

theorem bright (k : ℕ) (s : Bool) : entry k (arrived k s) = if s then signal k else -signal k := by
  rw [routed,(opposite k).1,(opposite k).2.1]

theorem picked (k : ℕ) (s : Bool) : Executes step (filtered k s) (here k) (arrived k s) := by
  refine (executes_append step _ _ _ _).mpr ⟨clipped k s,?_,?_⟩
  · refine (executes_append step _ _ _ _).mpr ⟨_,(Relay211.cut (here k)).2.1,_,⟨?_,rfl⟩,rfl⟩
    change ∃ p, TwoWays.secondOpen s ((intermediate k).1.2 p (eastAt k))
    refine ⟨site,allowed (arm k) _ s ?_⟩
    change (if s then (parts k).1 else (parts k).2) ≠ 0
    cases s
    · intro h
      have a := (opposite k).2.1
      change (parts k).2 = 0 at h
      rw [h,mul_zero] at a
      exact (neg_ne_zero.mpr (signalLive k)) a.symm
    exact (opposite k).1.symm ▸ signalLive k
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem noClick (k : ℕ) : ¬ ∃ z, Executes step (test k) (land k) z :=
  fun h => (requires k _ h) (dark k)

theorem click (k : ℕ) (s : Bool) :
    Executes step (test k) (arrived k s) (detected k (arrived k s)) := by
  apply activates
  rw [bright]
  cases s <;> simp [signalLive]
end

end Seeker.Relay212
