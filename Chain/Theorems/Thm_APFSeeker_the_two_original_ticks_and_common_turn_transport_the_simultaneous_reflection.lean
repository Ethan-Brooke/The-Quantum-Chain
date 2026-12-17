/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_two_original_ticks_and_common_turn_transport_the_simultaneous_reflection
title: The simultaneous reflection follows both actual clocks and commutes with the common knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The simultaneous reflection follows both actual clocks and commutes with the common knock. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheJointReflectionAndPaidReceiverComparison

set_option autoImplicit false
namespace Seeker.Profile210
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
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem rightStep (b : Fin 3) (F : JField) :
    rightR (b+1) (tickSecond (b+1) F) = tickSecond (b+1) (rightR b F) := by
  funext p q
  exact Prod.ext (congrFun (Before117.reflectTick b (fun t => (F p t).1)).symm q)
    (congrFun (Before117.reflectTick b (fun t => (F p t).2)).symm q)

theorem rightPass (b i : Fin 3) (F : JField) :
    rightR b (tickFirst i F) = tickFirst i (rightR b F) := by
  funext p q
  fin_cases b <;> ext <;>
    simp [rightR,reflectAt,Before117.spin,tickFirst,swapJ,tickField,relay] <;> ring

theorem rightTurn (b : Fin 3) (F : JField) :
    rightR b (turnField F) = turnField (rightR b F) := by
  funext p q
  fin_cases b <;> ext <;>
    simp [rightR,reflectAt,Before117.spin,turnField,turnJ,turn_eq]

theorem leftStep (a : Fin 3) (F : JField) :
    leftR (a+1) (tickFirst (a+1) F) = tickFirst (a+1) (leftR a F) := by
  unfold leftR
  rw [swap1,rightStep,swap2]

theorem leftPass (a i : Fin 3) (F : JField) :
    leftR a (tickSecond i F) = tickSecond i (leftR a F) := by
  unfold leftR
  rw [swap2,rightPass,swap1]

theorem firstR (a b : Fin 3) (F : JField) :
    reflect (a+1,b) (tickFirst (a+1) F) = tickFirst (a+1) (reflect (a,b) F) := by
  simp only [reflect,rightPass,leftStep]

theorem secondR (a b : Fin 3) (F : JField) :
    reflect (a,b+1) (tickSecond (b+1) F) = tickSecond (b+1) (reflect (a,b) F) := by
  simp only [reflect,rightStep,leftPass]

theorem turnR (g : GCtx) (F : JField) :
    reflect g (turnField F) = turnField (reflect g F) := by
  simp only [reflect,leftR,rightTurn,turnFlip]

theorem homeHidden {F : JField} (e : hidden (0,0) F) :
    gainPair false (F site site) = zeroJ := by
  have h := congrFun (congrFun e site) site
  let J := F site site
  change ((⟨J.1.r,J.1.x,-J.1.y,-J.1.z⟩,⟨-J.2.r,-J.2.x,- -J.2.y,- -J.2.z⟩) : Joint2) = J at h
  change gainPair false J = _
  simp only [Prod.ext_iff,Num4.ext_iff] at h
  ext <;> simp only [gainPair,zeroJ] <;> omega
end

end Seeker.Profile210
