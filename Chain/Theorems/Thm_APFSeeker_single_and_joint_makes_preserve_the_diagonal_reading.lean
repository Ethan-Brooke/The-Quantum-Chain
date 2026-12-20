/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_single_and_joint_makes_preserve_the_diagonal_reading
title: All native single and paired makes commute with the diagonal comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: All native single and paired makes commute with the diagonal comparison. Supplied world and the original typed continuation domain.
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

open TwoWaysGrid (madeF madePairF madeFirstF madeSecondF)
open TwoWays (gainFirst gainSecond)

theorem emptyView (a s : ℤ) : view a s zeroJ = zeroJ := by
  simp [view,line,zeroJ]

theorem scanSingle (a b n : ℤ) (w : Bool) (p : V3) (s : Bool) (F : JField) :
    scan a b n (madeF w p s F) = madeF w p s (scan a b n F) := by
  funext u v
  cases w
  · by_cases h : v = p
    · subst v
      cases s <;> simp [madeF,madeSecondF,scan,view,line,gainSecond,MarkWorld.partOn]
    · simp only [madeF,madeSecondF,scan,if_neg h,emptyView]
  · by_cases h : u = p
    · subst u
      cases s <;> simp [madeF,madeFirstF,scan,view,line,gainFirst]
    · simp only [madeF,madeFirstF,scan,if_neg h,emptyView]

theorem scanPair (a b n : ℤ) (p : V3) (s : Bool) (F : JField) :
    scan a b n (madePairF p s F) = madePairF p s (scan a b n F) := by
  funext u v
  by_cases h : u = p ∧ v = p
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [scan,view,line,madePairF,onlyAtJ,gainPair]
  · simp only [scan,madePairF,onlyAtJ,if_neg h,emptyView]

end Seeker.Choice273
