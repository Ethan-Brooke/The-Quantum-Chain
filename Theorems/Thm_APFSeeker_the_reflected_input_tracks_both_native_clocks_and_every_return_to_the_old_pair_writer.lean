/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_reflected_input_tracks_both_native_clocks_and_every_return_to_the_old_pair_writer
title: The first coordinate reflection follows both clocks, the common knock and home recapture
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: The first coordinate reflection follows both clocks, the common knock and home recapture. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockReflectionAndTheSinglePairProbeOfTheJoinedOutput

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

open APFPaper6.TwoWaysGrid (swapJ gainPair)
open Seeker.Before117 (spin mirror reflectAt reflectTick)
open APFPaper6.MarkGrid (tickField)

theorem firstTick (a : Fin 3) (F : JField) :
    tickFirst (a+1) (reflect a F) = reflect (a+1) (tickFirst (a+1) F) := by
  funext p q
  let f := fun x => (swapJ (F x q)).1
  let g := fun x => (swapJ (F x q)).2
  change swapJ (tickField (a+1) (reflectAt a f) p,tickField (a+1) (reflectAt a g) p) =
    swapJ (reflectAt (a+1) (tickField (a+1) f) p,reflectAt (a+1) (tickField (a+1) g) p)
  rw [reflectTick,reflectTick]

theorem secondTick (a i : Fin 3) (F : JField) :
    tickSecond i (reflect a F) = reflect a (tickSecond i F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [tickSecond,tickField,reflect,spin,swapJ,MarkWorld.relay] <;> ring

theorem knock (a : Fin 3) (F : JField) :
    turnField (reflect a F) = reflect a (turnField F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,reflect,spin,swapJ]

theorem home (F : JField) :
    TwoWaysGrid.pairOpen false (F site site) ↔
    TwoWaysGrid.pairOpen false (reflect 0 F site site) := by
  simp [TwoWaysGrid.pairOpen,reflect,gainPair,spin,mirror,swapJ,site,zeroJ]

theorem again (F : JField) :
    TwoWaysGrid.madePairF site false (reflect 0 F) =
      reflect 0 (TwoWaysGrid.madePairF site false F) := by
  funext p q
  have mir : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  have orig : mirror site = site := rfl
  by_cases h : p = site ∧ q = site <;>
    simp [TwoWaysGrid.madePairF,onlyAtJ,reflect,mir,orig,spin,swapJ,gainPair,h,zeroJ]

theorem launchFlip :
    reflect 0 live = seed 0 (-4) 0 (-4) := by
  funext p q
  have mir : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  by_cases h : p = site ∧ q = site <;>
    simp [live,seed,onlyAtJ,reflect,mir,show mirror site = site from rfl,spin,swapJ,raw,h,zeroJ]

end Seeker.Fork240
