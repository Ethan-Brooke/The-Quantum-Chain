/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_each_station_has_a_dark_arrival_and_two_six_key_positive_trials
title: Original service to any station, the blocked probe, the two successful interventions and full capacity obligations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Original service to any station, the blocked probe, the two successful interventions and full capacity obligations. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_filtering_either_component_at_the_moving_site_opens_the_dark_output_of_the_same_field
import Theorems.Thm_APFSeeker_the_intervention_and_detector_retain_their_exact_keys_at_every_distance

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

open Seeker.Relay211 (priced service price)

theorem oldPair : served.1.1 (pairKey site) = true := by
  change decide (pairKey site = pairKey site) = true
  simp

theorem paidPair (k : ℕ) (s : Bool) :
    (arrived k s).1.1 (pairKey site) = true := by
  change Function.update served.1.1 (TiedGrid.wayRec false (0,1) (eastAt k) s) true (pairKey site) = true
  rw [Function.update_of_ne (by intro h; cases h),oldPair]

theorem retained (k : ℕ) (s : Bool) :
    let d := detected k (arrived k s)
    d.1.1 (TiedGrid.wayRec true (0,0) site (arm k)) = true ∧
    d.1.1 (TiedGrid.wayRec false (0,0) (station k) false) = true ∧
    d.1.1 (TiedGrid.wayRec false (0,1) (eastAt k) s) = true ∧
    d.1.1 (pairKey site) = true := by
  let j := TiedGrid.wayRec true (0,0) site (arm k)
  let l := TiedGrid.wayRec false (0,0) (station k) false
  let m := TiedGrid.wayRec false (0,1) (eastAt k) s
  let f := Function.update (Function.update (Function.update served.1.1 m true) l true) j true
  change f j = true ∧ f l = true ∧ f m = true ∧ f (pairKey site) = true
  have mj : m ≠ j := by simp [m,j,TiedGrid.wayRec,TwoWaysGrid.recAt]
  have ml : m ≠ l := by simp [m,l,TiedGrid.wayRec,TwoWaysGrid.recAt,eastAt,station,tip,V3.ext_iff]
  have lj : l ≠ j := by simp [l,j,TiedGrid.wayRec,TwoWaysGrid.recAt]
  have jp : pairKey site ≠ j := by unfold j; intro e; cases e
  have lp : pairKey site ≠ l := by unfold l; intro e; cases e
  have mp : pairKey site ≠ m := by unfold m; intro e; cases e
  simp [f,mj,ml,lj,jp,lp,mp,oldPair]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront (2*k)) (here k) ∧
    Complete C hr b (nextFront (index k)) (land k) ∧
    entry k (land k) = 0 ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(nextFront (index k)).append (test k)⟩ ∧
    ∀ s, entry k (arrived k s) = (if s then signal k else -signal k) ∧
      entry k (arrived k s) ≠ 0 ∧
      priced C hr b (runFiltered k s) (arrived k s) (insert (filterKey k s) keys) 4 ∧
      priced C hr b ((runFiltered k s).append (test k)) (detected k (arrived k s))
        (insert (filterKey k s) (insert (rowKey k) (insert (probeKey k) keys))) 6 := by
  obtain ⟨a,h,u,_⟩ := intact C hc hr b (2*k)
  have t := (intact C hc hr b (index k)).2.2.1
  refine ⟨a,h,u,t,dark k,fun e => noClick k ((t.2.2.2.2.2 (test k)).mp e).1,?_⟩
  intro s
  have ex : Executes step (runFiltered k s) (launch b) (arrived k s) :=
    (executes_append step _ _ _ _).mpr ⟨_,u.1,picked k s⟩
  have c := comparison k s
  exact ⟨bright k s,requires k _ ⟨_,click k s⟩,
    price ex (service C hr rfl (paidPair k s) h.2.2.1) (prices k s).1 (four k s),
    price ((executes_append step _ _ _ _).mpr ⟨_,ex,click k s⟩)
      (service C hr rfl (retained k s).2.2.2 h.2.2.1) c.2.2.1 c.2.2.2⟩
end

end Seeker.Relay212
