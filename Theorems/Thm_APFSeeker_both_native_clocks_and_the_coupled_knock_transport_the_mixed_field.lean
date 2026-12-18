/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_both_native_clocks_and_the_coupled_knock_transport_the_mixed_field
title: Both typed clocks and the actual coupled knock transport the comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Both typed clocks and the actual coupled knock transport the comparison. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

theorem onSlice (a : Fin 3) (f : V3 → Num4) :
    tickField (a+1) (blend a f) = blend (a+1) (tickField (a+1) f) := by
  funext q
  conv => rhs; unfold blend
  rw [← reflectTick]
  apply Num4.ext <;> simp [tickField,MarkWorld.relay,blend,plusI] <;> ring

theorem onSecond (a : Fin 3) (F : JField) :
    tickSecond (a+1) (mix a F) = mix (a+1) (tickSecond (a+1) F) := by
  funext p q
  exact Prod.ext (congrFun (onSlice a (fun r => (F p r).1)) q)
    (congrFun (onSlice a (fun r => (F p r).2)) q)

theorem onFirst (a i : Fin 3) (F : JField) :
    tickFirst i (mix a F) = mix a (tickFirst i F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [tickFirst,mix,blend,plusI,reflectAt,spin,swapJ,tickField,MarkWorld.relay] <;> ring

theorem onKnock (a : Fin 3) (F : JField) :
    turnField (mix a F) = mix a (turnField F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,mix,blend,plusI,reflectAt,spin] <;> ring

end Seeker.Contact272
