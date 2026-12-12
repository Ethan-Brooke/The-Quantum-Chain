/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_full_second_way_returns_at_home_by_one_scalar_without_leakage_to_the_other_heading
title: The full home impulse has zero off-diagonal entries at every completed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: The three-axis reflection and both original impulse columns give the unprojected return at every first-way position.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheNativeSliceSymmetryAndMatchingHomeColumnsBeforeTheFirstWrite

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

/-- Cycle the earlier spin symmetry to the two axes flipped at clock zero. -/
theorem reflectTick (a : Fin 3) (f : Slice) :
    tickField (a+1) (reflectAt a f) = reflectAt (a+1) (tickField (a+1) f) := by
  funext p
  fin_cases a <;>
    norm_num [reflectAt,spin,mirror,tickField,relay,behind,ahead,Fin.add_def,
      sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

theorem upperReturn (n : ℕ) :
    (advance^[n]) (impulse false) site = ⟨(gain n).1,(gain n).2,0,0⟩ := by
  have half (f : Slice) : advance (reflectAt 0 f) = reflectAt 0 (advance f) := by
    change tickField ((2:Fin 3)+1) (tickField ((1:Fin 3)+1)
      (tickField ((0:Fin 3)+1) (reflectAt 0 f))) = _
    rw [reflectTick]
    change tickField ((2:Fin 3)+1) (tickField ((1:Fin 3)+1) (reflectAt 1 _)) = _
    rw [reflectTick]
    change tickField ((2:Fin 3)+1) (reflectAt 2 _) = _
    rw [reflectTick]
    rfl
  have sym : reflectAt 0 ((advance^[n]) (impulse false)) = (advance^[n]) (impulse false) := by
    induction n with
    | zero =>
      funext p
      have h : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
      by_cases e : p = site
      · subst p; rfl
      · simp [reflectAt,spin,impulse,onlyAt,h,e]
    | succ n ih => rw [Function.iterate_succ_apply',← half,ih]
  have eq := congrFun sym site
  let v := (advance^[n]) (impulse false) site
  change (⟨v.r,v.x,-v.y,-v.z⟩ : Num4) = v at eq
  have a := congrArg Num4.y eq
  have b := congrArg Num4.z eq
  change -v.y = v.y at a
  change -v.z = v.z at b
  change v = ⟨v.r,v.x,0,0⟩
  exact Num4.ext rfl rfl (show v.y = 0 by omega) (show v.z = 0 by omega)

private theorem scaleAdvance (n : ℕ) (v : ℤ × ℤ) (f : Slice) :
    (advance^[n]) (fun p => num v (f p)) = fun p => num v (((advance^[n]) f) p) := by
  have one (k : Fin 3) (s : Slice) :
      tickField k (fun p => num v (s p)) = fun p => num v (tickField k s p) := by
    funext p
    apply Num4.ext <;> simp [num,tickField,cmul,relay] <;> ring
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,advance,one]

/-- No projection here. The comparison holds over the whole first coordinate. -/
theorem fullColumn (n : ℕ) (j : Joint2) (p : V3) :
    let F := onlyAtJ site site (gainPair false j)
    ((fly^[n]) F) p site = joint (gain n) (F p site) := by
  intro F
  let row (b : Bool) (G : JField) : Slice := fun q => if b then (G p q).2 else (G p q).1
  have along (b : Bool) (G : JField) : row b ((fly^[n]) G) = (advance^[n]) (row b G) := by
    have tick (H : JField) : row b (fly H) = advance (row b H) := by cases b <;> rfl
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',tick,ih]
  let v := ((F p site).1.y,(F p site).1.z)
  let w := ((F p site).2.r,(F p site).2.x)
  have l : row false F = fun q => num v (impulse true q) := by
    funext q
    by_cases a : p = site <;> by_cases b : q = site <;>
      simp [F,row,v,onlyAtJ,impulse,onlyAt,gainPair,zeroJ,num,cmul,a,b]
  have r : row true F = fun q => num w (impulse false q) := by
    funext q
    by_cases a : p = site <;> by_cases b : q = site <;>
      simp [F,row,w,onlyAtJ,impulse,onlyAt,gainPair,zeroJ,num,cmul,a,b]
  have lo := congrFun (along false F) site
  have hi := congrFun (along true F) site
  rw [l,scaleAdvance] at lo
  rw [r,scaleAdvance] at hi
  change ((fly^[n]) F p site).1 = num v ((advance^[n]) (impulse true) site) at lo
  change ((fly^[n]) F p site).2 = num w ((advance^[n]) (impulse false) site) at hi
  rw [Seeker.FlightSymbol.equalDiagonal,upperReturn] at lo
  rw [upperReturn] at hi
  apply Prod.ext
  · rw [lo]
    by_cases a : p = site <;> apply Num4.ext <;>
      simp [v,joint,num,cmul,exchange,F,onlyAtJ,gainPair,zeroJ,a] <;> ring
  · rw [hi]
    by_cases a : p = site <;> apply Num4.ext <;>
      simp [w,joint,num,cmul,F,onlyAtJ,gainPair,zeroJ,a] <;> ring

end Seeker.Before117
