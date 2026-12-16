/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_TheNineCorrectionsToTheMovingRow
title: Two height slices with four changes each and one correction at the origin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Two height slices with four changes each and one correction at the origin. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_EightFixedLinksAndTheTwoOriginalLaunches

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

def rawAt (q : V3) := (twiceQ net (onlyAtJ site site (seed false)) site q).1
def flatAt (q : V3) := (fly (fly impulse) site q).1
def inRange (q : V3) : Prop :=
  (q.x = -2 ∨ q.x = 0 ∨ q.x = 2) ∧ (q.y = -2 ∨ q.y = 0 ∨ q.y = 2) ∧
  (q.z = -2 ∨ q.z = 0 ∨ q.z = 2)

def delta (q : V3) : Num4 :=
  let v := rawAt q
  let u := flatAt q
  ⟨v.r - u.r,v.x - u.x,v.y - u.y,v.z - u.z⟩

def dotAt (p q : V3) (a : ℤ) := if q = p then a else 0

def listAt (q : V3) : Num4 :=
  ⟨0, dotAt ⟨2,0,2⟩ q 8 + dotAt ⟨0,-2,2⟩ q 8 +
      dotAt ⟨2,0,-2⟩ q 8 + dotAt ⟨0,-2,-2⟩ q 8, dotAt site q 16,
      dotAt ⟨0,0,2⟩ q 8 + dotAt ⟨-2,2,2⟩ q (-8) +
      dotAt ⟨0,0,-2⟩ q (-8) + dotAt ⟨-2,2,-2⟩ q 8⟩

def sliceAt (z : ℤ) (a : ℂ) : Packet :=
  spot ⟨2,0,z⟩ (8*I,0) + spot ⟨0,-2,z⟩ (8*I,0) +
  (spot ⟨0,0,z⟩ (0,a) + spot ⟨-2,2,z⟩ (0,-a))

end

end Seeker.Next218
