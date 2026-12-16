/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_TheRemainingReceiverTestsAndTwoFreshAddresses
title: Continuations after the original three records and tests of two other receiver addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: Continuations after the original three records and tests of two other receiver addresses. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_literal_signed_targets_have_the_same_paid_readings_as_the_served_flight
import Theorems.Thm_APFSeeker_the_zero_pattern_for_even_and_odd_returns_is_equivalent_to_agreement_of_every_three_key_test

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

def paid (C : NNReal) (x : Room) (u : WordFrom Fr gTwo) : Prop :=
  (∃ v, Executes step u.2 x v) ∧ calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo

def req (p : Bool) : Fr gTwo gTwo :=
  if p then .grid gTwo.2 (.mkPair (0,0) site true)
  else .grid gTwo.2 (.mk (0,0) false peak false)

def address (p : Bool) : Rec gTwo :=
  if p then .inl (TiedGrid.pairRec (0,0) site true)
  else .inl (TiedGrid.wayRec false (0,0) peak false)

def ask (p : Bool) : Word Fr gTwo gTwo := Word.single (req p)

def old : Word Fr gTwo gTwo := Word.single (writer site)

def extraTest (p : Bool) (w : Word Fr gTwo gTwo) :=
  charge w = {address p} ∧ address p ∉ keys ∧
  ∀ l : Word Fr gTwo gTwo, charge l = keys →
    charge (l.append w) = insert (address p) keys ∧
    calibration gTwo (charge (l.append w)) = 4 ∧
    ∀ ε, Price086.bill86 ε (l.append w) = 4*ε

def separates (x y : Room) (w : Word Fr gTwo gTwo) : Prop :=
  (∃ z, Executes step w x z) ∧ ¬ ∃ z, Executes step w y z
end

end Seeker.Profile210
