/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_incoming_frontier_level_of_the_native_fourth_address_effect_is_one
title: The incoming frontier gives the original fourth-address effect level one on its live cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Master Radius102.height102, Sib's at-place joint matrix, original named fourth-address test.
status: Supplied original serving world and either of its prescribed outward depths.
statement: At maximal positive height, every incoming joint is already on the selected second-way side. Its normalized at-place score is one when the joint is live.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_local_fourth_address_score_is_positive_exactly_on_the_native_field_support
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock
import Definitions.Def_APFSeeker_TheThreeOriginalFinishesAndTheNextUseOfTheSameCompleteService

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (gainSecond secondOpen)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFPaper6.MarkGrid (tickField ahead)
open APFSib.Place (stateAt toC makingM)
open Seeker.Dispatch (Room)
open Seeker.Coupling (height neighbors)
open Seeker.Radius102 (reached elapsed phaseTicks height102)
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (room101 roomSucc101)
open Seeker.Reuse116 (finish depth)
open Seeker.Order102 (previous102)

namespace Seeker.Field121

/-- At the next positive extreme only the arrival from behind contributes. -/
theorem frontierTick (F : JField) (h : ℤ) (capF : Seeker.Radius102.bounded F h)
    (k : Fin 3) (p q : V3) (edge : height q = h+1) :
    tickSecond k F p q = Seeker.Radius102.front (F p (APFPaper6.MarkGrid.behind k q)) := by
  have empty := capF p (ahead k q) (by rw [(neighbors q k).2,edge]; omega)
  simp only [tickSecond,tickField,empty]
  rfl

/-- The last tick's negative component would have to come from above the support before that tick. -/
theorem frontierProjection (C : NNReal) (hr : Respects C) (base y : Room)
    (hy : y ∈ served92 C hr base) (n : ℕ) (p q : V3)
    (hq : height q = elapsed (n+1) .first) :
    gainSecond true ((room101 (n+1) y).1.2 p q) = (room101 (n+1) y).1.2 p q := by
  let F : JField := (reached n .third y).1.2
  have far : F p (ahead 0 q) = zeroJ := by
    apply (height102 C hr base y hy n .third).1.1
    rw [(neighbors q 0).2,hq]
    simp only [elapsed,phaseTicks,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    omega
  rw [roomSucc101]
  change gainSecond true (tickSecond 0 F p q) = tickSecond 0 F p q
  simp only [tickSecond,tickField,far]
  rfl

/-- The normalized score is exactly one before the make at any live cell on the named onward frontier. -/
theorem frontierLevel (C : NNReal) (hr : Respects C) (base y : Room)
    (hy : y ∈ served92 C hr base) (b : Bool) (q : V3)
    (hq : height q = elapsed (depth b .onward) .first) (p : V3)
    (live : secondOpen true ((finish b .onward y).1.2 p q)) :
    stateAt (toC ((finish b .onward y).1.2 p q)) (makingM false true) = 1 := by
  have field : (finish b .onward y).1.2 = (room101 (previous102 b + 1 + 1) y).1.2 := by
    cases b <;> rfl
  have fixed := frontierProjection C hr base y hy (previous102 b + 1) p q hq
  rw [←field] at fixed
  have positive := (localPositive _).mpr live
  rw [localShare,fixed] at positive ⊢
  apply div_self
  intro zero
  simp [zero] at positive

end Seeker.Field121
