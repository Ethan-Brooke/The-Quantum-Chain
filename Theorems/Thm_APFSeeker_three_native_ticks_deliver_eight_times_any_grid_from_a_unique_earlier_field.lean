/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_three_native_ticks_deliver_eight_times_any_grid_from_a_unique_earlier_field
title: Each grid has a unique preimage at scale eight under the three native second-way ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Each grid has a unique preimage at scale eight under the three native second-way ticks. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerEdgesAndTheThreeTickPreparationOfAProductClass

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf secondOpen)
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

theorem afterBack (a : Fin 3) (f : V3 → Num4) (q : V3) :
    tickField a (back a f) q = num (2,0) (f q) := by
  have t : ahead a (behind a q) = q := by
    cases q; fin_cases a <;> simp [ahead,behind]
  have u : behind a (ahead a q) = q := by
    cases q; fin_cases a <;> simp [ahead,behind]
  apply Num4.ext <;> simp [tickField,back,relay,t,u,num,TwoWays.cmul] <;> ring

theorem beforeBack (a : Fin 3) (f : V3 → Num4) (q : V3) :
    back a (tickField a f) q = num (2,0) (f q) := by
  have t : ahead a (behind a q) = q := by
    cases q; fin_cases a <;> simp [ahead,behind]
  have u : behind a (ahead a q) = q := by
    cases q; fin_cases a <;> simp [ahead,behind]
  apply Num4.ext <;> simp [tickField,back,relay,t,u,num,TwoWays.cmul] <;> ring

theorem push (a : Fin 3) (F : JField) :
    tickSecond a (backRow a F) = field (2,0) F := by
  funext p q
  exact Prod.ext (afterBack a (fun b => (F p b).1) q) (afterBack a (fun b => (F p b).2) q)

theorem pull (a : Fin 3) (F : JField) :
    backRow a (tickSecond a F) = field (2,0) F := by
  funext p q
  exact Prod.ext (beforeBack a (fun b => (F p b).1) q) (beforeBack a (fun b => (F p b).2) q)

theorem deliver (F : JField) : LoadedInlet.fly (packet F) = field (8,0) F := by
  unfold LoadedInlet.fly packet
  rw [push,(CornerScalar.tick _ _ _).2,push,(CornerScalar.tick _ _ _).2,
    (CornerScalar.tick _ _ _).2,push]
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [field,joint,num,TwoWays.cmul] <;> ring

theorem faithful (a : Fin 3) {F G : JField} (h : tickSecond a F = tickSecond a G) :
    F = G := by
  have eq := congrArg (backRow a) h
  rw [pull,pull] at eq
  funext p q
  have e := congrFun (congrFun eq p) q
  simp [field,joint,num,TwoWays.cmul,Num4.ext_iff] at e
  exact Prod.ext (Num4.ext (by omega) (by omega) (by omega) (by omega))
    (Num4.ext (by omega) (by omega) (by omega) (by omega))

theorem uniquePacket (F G : JField) : LoadedInlet.fly G = field (8,0) F ↔ G = packet F := by
  rw [← deliver]
  exact ⟨fun h => faithful 1 (faithful 2 (faithful 0 h)),congrArg LoadedInlet.fly⟩

end Seeker.Source242
