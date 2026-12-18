/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_diagonal_reading_follows_either_traveling_clock_and_the_coupled_knock
title: The diagonal comparison moves with either clock and with the coupled knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The diagonal comparison moves with either clock and with the coupled knock. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AlternatingDiagonalReadingsOfTheTravelingPair

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

open MarkGrid (behind ahead)

theorem phaseStep (n : ℤ) (k : Fin 3) (p q : V3) :
    phase n (behind k p) q = phase (n+1) p q ∧
    phase n (ahead k p) q = -phase (n+1) p q ∧
    phase n p (behind k q) = phase (n+1) p q ∧
    phase n p (ahead k q) = -phase (n+1) p q ∧
    phase n p q = -phase (n+2) p q := by
  fin_cases k <;> simp only [phase,position,behind,ahead] <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega

theorem scanFirst (a b n : ℤ) (k : Fin 3) (F : JField) :
    scan a b (n+1) (tickFirst k F) = tickFirst k (scan a b n F) := by
  funext p q
  obtain ⟨x,y,_⟩ := phaseStep n k p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickFirst,swapJ,tickField,MarkWorld.relay,scan,view,line,x,y] <;> ring

theorem scanSecond (a b n : ℤ) (k : Fin 3) (F : JField) :
    scan a b (n+1) (tickSecond k F) = tickSecond k (scan a b n F) := by
  funext p q
  obtain ⟨_,_,x,y,_⟩ := phaseStep n k p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickSecond,tickField,MarkWorld.relay,scan,view,line,x,y] <;> ring

theorem scanTurn (a b n : ℤ) (F : JField) :
    scan a b (n+2) (turnField F) = turnField (scan a b n F) := by
  funext p q
  obtain ⟨_,_,_,_,x⟩ := phaseStep n 0 p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [turnField,turnJ,turnInPlace,uTurn,qmul,scan,view,line,x] <;> ring

end Seeker.Choice273
