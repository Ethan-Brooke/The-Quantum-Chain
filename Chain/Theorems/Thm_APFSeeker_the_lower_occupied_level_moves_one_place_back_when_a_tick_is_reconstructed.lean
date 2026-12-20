/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_lower_occupied_level_moves_one_place_back_when_a_tick_is_reconstructed
title: The occupied lower edge retreats exactly one level in any integer preimage
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The occupied lower edge retreats exactly one level in any integer preimage. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_three_native_ticks_deliver_eight_times_any_grid_from_a_unique_earlier_field

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

open APFOne.CornerScalar (field joint num)

theorem uniqueEdge {n m : ℕ} {F : JField} (a : edge n F) (b : edge m F) : n = m := by
  have le {i j : ℕ} (u : edge i F) (v : edge j F) : i ≤ j := by
    obtain ⟨_,q,h,p,s⟩ := u
    by_contra k
    rw [v.1 p q (by omega)] at s
    simp [zeroJ,TwoWays.secondOpen,SideOpen] at s
  exact Nat.le_antisymm (le a b) (le b a)

theorem retreat (a : Fin 3) {F : JField} {n : ℕ}
    (h : edge n (tickSecond a F)) : edge (n+1) F := by
  have eq (p q : V3) := congrFun (congrFun (pull a F) p) q
  obtain ⟨lo,q,t,p,live⟩ := h
  constructor
  · intro r v small
    have x := eq r v
    have a₁ := lo r (ahead a v) (by rw [(Coupling.neighbors v a).2]; omega)
    have a₂ := lo r (behind a v) (by rw [(Coupling.neighbors v a).1]; omega)
    simp [backRow,back,a₁,a₂,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at x
    simp [zeroJ,Prod.ext_iff,Num4.ext_iff]
    omega
  · have hv := (Coupling.neighbors q a).1
    refine ⟨behind a q,by omega,p,?_⟩
    have e := eq p (behind a q)
    have u : ahead a (behind a q) = q := by cases q; fin_cases a <;> simp [ahead,behind]
    have v := lo p (behind a (behind a q)) (by rw [(Coupling.neighbors _ _).1]; omega)
    simp [backRow,back,u,v,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at e
    simp [TwoWays.secondOpen,SideOpen] at live ⊢
    omega

theorem transposeTwice (F : JField) : transpose (transpose F) = F := rfl

theorem across (a : Fin 3) (F : JField) :
    transpose (tickFirst a F) = tickSecond a (transpose F) := rfl

theorem parallel (a : Fin 3) (F : JField) :
    transpose (tickSecond a F) = tickFirst a (transpose F) := rfl

end Seeker.Source242
