/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_leading_plane_is_the_actual_second_way_of_the_uncaptured_service
title: Both rows of the native travelling field follow the complex recurrence from the original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Both rows of the native travelling field follow the complex recurrence from the original service. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_complex_flight_is_zero_above_the_moving_plane_and_has_an_exact_edge_rule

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

theorem bothRows (J : Joint2) (n : ℕ) (q : V3) :
    see ((fly^[n]) (seed J)) site q =
      (wave (toC J.1) n q,wave (toC J.2) n q) := by
  induction n generalizing q with
  | zero =>
    by_cases a : q = site <;> simp [see,wave,start,seed,onlyAtJ,a,zeroJ,toC]
  | succ n ih =>
    rw [Function.iterate_succ_apply',fly,tickReads,tickReads,tickReads,
      show wave (toC J.1) (n+1) = cRound (wave (toC J.1) n) from Function.iterate_succ_apply' _ _ _,
      show wave (toC J.2) (n+1) = cRound (wave (toC J.2) n) from Function.iterate_succ_apply' _ _ _]
    simp only [move,cRound,cTick,ih]

theorem intact (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront n) (room101 n served) ∧
    (room101 n served).1.1 = served.1.1 ∧ (room101 n served).2 = served.2 ∧
    charge (laps101 n) = ∅ := by
  obtain ⟨a,h,_⟩ := Mirror209.named C hc hr b
  exact ⟨a,h,Relay211.extend C hr b _ _ _ _ h (lapRun101 n served)
    (by rw [lapCharge101]; exact Finset.empty_subset _)
    (Profile210.preservesTask C hr (x:=served) rfl rfl h.2.2.1),rfl,rfl,lapCharge101 n⟩

theorem reached (n : ℕ) (q : V3) :
    see (room101 n served).1.2 site q =
      (wave (toC origin.1) n q,wave (toC origin.2) n q) := by
  change see ((fly^[n]) served.1.2) site q = _
  rw [ground]
  exact bothRows origin n q

theorem emptyAhead (n : ℕ) (x y z : ℤ) (e : (n:ℤ) < z) :
    (room101 n served).1.2 site ⟨x,y,z⟩ = zeroJ := by
  apply (zeroRead _).mp
  change see (room101 n served).1.2 site ⟨x,y,z⟩ = _
  rw [reached,outsideWave _ _ _ _ _ e,outsideWave _ _ _ _ _ e]
  rfl
end

end Seeker.Relay212
