/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_full_complex_flight_is_zero_above_the_moving_plane_and_has_an_exact_edge_rule
title: The outer plane follows from the free tick itself and obeys a two dimensional recurrence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The outer plane follows from the free tick itself and obeys a two dimensional recurrence. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoCommutingDirectionsOfTheUninterruptedFront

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

theorem outsideWave (v : C2) (n : ℕ) (x y z : ℤ) (hz : (n:ℤ) < z) :
    wave v n ⟨x,y,z⟩ = 0 := by
  induction n generalizing x y z with
  | zero => simp [wave,start,site,V3.ext_iff,show z ≠ 0 by omega]
  | succ n ih =>
    have a (p q : ℤ) : wave v n ⟨p,q,z-1⟩ = 0 := ih _ _ _ (by omega)
    have b (p q : ℤ) : wave v n ⟨p,q,z+1⟩ = 0 := ih _ _ _ (by omega)
    rw [show wave v (n+1) = cRound (wave v n) from Function.iterate_succ_apply' _ _ _]
    simp [cRound,cTick,cRelay,behind,ahead,a,b]

theorem edgeRule (v : C2) (n : ℕ) (x y : ℤ) :
    let f := fun (p q : ℤ) => wave v n ⟨p,q,n⟩
    let rise := fun p => (f p (y-1)).1 + I * (f p (y-1)).2 +
      (I * (f p (y+1)).1 + (f p (y+1)).2)
    wave v (n+1) ⟨x,y,n+1⟩ = (rise (x-1),rise (x+1)) := by
  intro f rise
  have h (p q : ℤ) : wave v n ⟨p,q,(n:ℤ)+1+1⟩ = 0 := outsideWave v n p q _ (by omega)
  rw [show wave v (n+1) = cRound (wave v n) from Function.iterate_succ_apply' _ _ _]
  apply Prod.ext <;>
    simp [cRound,cTick,cRelay,behind,ahead,h,rise,f,mul_sub,← mul_assoc]

theorem nextSheet (v : C2) (n : ℕ) (y : ℤ) :
    sheet v (n+1) y = pos (sheet v n (y-1)) + neg (sheet v n (y+1)) := by
  simp only [sheet,march,map_add,sub_add_cancel,add_sub_cancel_right]
  abel

theorem leading (v : C2) (n : ℕ) (x y : ℤ) :
    wave v (n+1) ⟨x,y,↑(n+1:ℕ)⟩ =
      (sheet v n y (x-1),sheet v n y (x+1)) := by
  induction n generalizing x y with
  | zero =>
    rw [Nat.cast_add,Nat.cast_one,edgeRule]
    have basic (p : ℤ) :
        (start v ⟨p,y-1,0⟩).1 + I * (start v ⟨p,y-1,0⟩).2 +
        (I * (start v ⟨p,y+1,0⟩).1 + (start v ⟨p,y+1,0⟩).2) = sheet v 0 y p := by
      by_cases a : p = 0 <;> by_cases b : y-1 = 0 <;> by_cases c : y+1 = 0 <;>
        simp [sheet,march,point,start,site,V3.ext_iff,a,b,c]
    exact Prod.ext (basic _) (basic _)
  | succ n ih =>
    rw [Nat.cast_succ,edgeRule,nextSheet]
    dsimp only
    simp only [ih,Pi.add_apply]
    rfl
end

end Seeker.Relay212
