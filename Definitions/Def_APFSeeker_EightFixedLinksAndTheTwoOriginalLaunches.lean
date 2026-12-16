/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_EightFixedLinksAndTheTwoOriginalLaunches
title: Seven half turns and a reverse quarter turn fixed through both motions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Seven half turns and a reverse quarter turn fixed through both motions. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_fixed_table_with_both_original_finishes_accepts_the_second_service_at_the_same_full_bill
import Theorems.Thm_APFSeeker_the_two_mode_match_and_the_operational_failure_on_the_original_b06_trial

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

def net : LinksQ := fun k q =>
  if k = 0 then
    if q = site then 3
    else if (q.x = -1 ∧ q.y = -2 ∨ q.x = -2 ∧ q.y = 2) ∧
      (q.z = -2 ∨ q.z = 2) then 2 else 0
  else if k = 1 then
    if q.x = 1 ∧ q.y = -1 ∧ (q.z = -1 ∨ q.z = 1) then 2 else 0
  else if q = ⟨-1,0,-1⟩ then 2 else 0

def seed (f : Bool) : Joint2 := (⟨0,0,0,if f then 4 else -4⟩,⟨0,0,0,0⟩)
def loaded (f : Bool) := put net (launch f)
def firstCut (f : Bool) := cutQ net (launch f)
def written (f : Bool) := Dispatch.shiftGrid (flatWrite named83) (onlyAtJ site site (seed f))
def ready (f : Bool) := ServingMotion.finish (written f)
def dest (f : Bool) := cutQ net (ready f)
def arrival (f : Bool) := put net (dest f)
def traceRow := sampleRow (dest false)
def offer (n : ℕ) := put net (Dispatch.shiftGrid (dest false)
  (placedKnock (cube n) (endpoint 2).1.2))

end

end Seeker.Next218
