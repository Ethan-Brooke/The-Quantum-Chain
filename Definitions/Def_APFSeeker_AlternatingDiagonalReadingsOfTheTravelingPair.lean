/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_AlternatingDiagonalReadingsOfTheTravelingPair
title: Two integer diagonal readings used to compare fields after a positive contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Two integer diagonal readings used to compare fields after a positive contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheReachedChoiceAndCompletedObservations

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

def position (p : V3) : ℤ := p.x + p.y + p.z

def phase (n : ℤ) (p q : V3) : ℤ :=
  if (position p + position q - n) % 4 < 2 then 1 else -1

/-- Upper and lower components take opposite diagonal readings.
The two integer coefficients allow the same transport proof to cover doubling. -/
def line (a s : ℤ) (v : Num4) : Num4 :=
  ⟨a*v.r+s*v.x,a*v.x+s*v.r,a*v.y-s*v.z,a*v.z-s*v.y⟩

def view (a s : ℤ) (j : TwoWays.Joint2) : TwoWays.Joint2 :=
  (line a s j.1,line a (-s) j.2)

def scan (a b n : ℤ) (F : JField) : JField :=
  fun p q => view a (b * phase n p q) (F p q)

/-- The field of y, doubled, is read off the field of x.
The comparison uses actual books and all the mark data. -/
def shadow {g : Ctx} (x y : St g) : Prop :=
  agree x y ∧ ∃ b n, scan 1 b n x.1.2 = scan 2 0 n y.1.2

end Seeker.Choice273
