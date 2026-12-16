/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_TheNativeFourthTickCutAndTheTwoPaidHomeTests
title: Typed fourth tick and common native home test including the entire spent key set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Typed fourth tick and common native home test including the entire spent key set. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIntermediateSitesTheRemoteReturnAndTheRepeatedOriginalWord

set_option autoImplicit false
namespace Seeker.Relay211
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
noncomputable section

def firstFour : Word Fr gTwo ((0,1),gTwo.2) :=
  flightWord91.append (Word.single (.grid _ (.tick2 (0,0))))
def nextTwo : Word Fr ((0,1),gTwo.2) gTwo :=
  (Word.single (Fr.grid gTwo.2 (.tick2 (0,1)))).append
    (Word.single (.grid _ (.tick2 (0,2))))
def middle (x : Room) : St ((0,1),gTwo.2) := ((x.1.1,fourth x.1.2),x.2)
def atSix (n : ℕ) := (block n).append outbound

def homeKey : Rec gTwo := .inl (TiedGrid.wayRec false (0,0) site false)
def homeSide : Fr gTwo gTwo := .grid _ (.mk (0,0) false site false)
def checkSide : Word Fr gTwo gTwo :=
  (Word.single homeSide).append (Word.single (.grid _ (.rd (0,0) false site false)))
def checkedWord (s : Bool) := (withSide s).append checkSide

def priced (C : NNReal) (hr : Respects C) (b : Bool) (w : Word Fr gTwo gTwo)
    (z : Room) (ks : Finset (Rec gTwo)) (k : ℕ) : Prop :=
  Executes step w (launch b) z ∧ satisfies C hr z ∧ charge w = ks ∧
  (∀ ε : NNReal, Price086.bill86 ε w = k * ε) ∧
  (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ k ≤ cap C gTwo) ∧
  ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo (launch b) ⟨t,w.append u⟩ ↔
    (∃ v, Executes step u z v) ∧ calibration gTwo (ks ∪ charge u) ≤ cap C gTwo
end

end Seeker.Relay211
