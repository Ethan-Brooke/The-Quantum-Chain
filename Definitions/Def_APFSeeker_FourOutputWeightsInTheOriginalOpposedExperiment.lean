/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_FourOutputWeightsInTheOriginalOpposedExperiment
title: A local lower bound measured on the first row at four specified output components
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: A local lower bound measured on the first row at four specified output components. The links are supplied at launch in the existing quarter-turn interpretation.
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

abbrev Field := V3 → Num4
def north (v : Num4) := v.r^2 + v.x^2
def south (v : Num4) := v.y^2 + v.z^2
def sizeN (v : Num4) := north v + south v
def pick (k : Fin 3) (L : LinksQ) (F : Field) := tickThrough k (L k) F
def afterY (L : LinksQ) (J : Joint2) :=
  pick 1 L (fun q => (onlyAtJ site site J site q).1)
def afterZ (L : LinksQ) (J : Joint2) := pick 2 L (afterY L J)
def afterX (L : LinksQ) (J : Joint2) := pick 0 L (afterZ L J)
def returning (L : LinksQ) (J : Joint2) := pick 1 L (afterX L J)
def outlets (F : Field) : ℤ :=
  north (F ⟨2,0,2⟩) + south (F ⟨0,0,2⟩) + north (F ⟨2,0,0⟩) + south (F site)
def rowOut (L : LinksQ) (J : Joint2) : Field :=
  fun q => (twiceQ L (onlyAtJ site site J) site q).1
def exchangeRow (n : ℕ) : Field :=
  fun q => (placedKnock (cube n) (endpoint 2).1.2 site q).1

end

end Seeker.Next218
