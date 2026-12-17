/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_TwoSensesInOneNativeTenTickFlight
title: Two counted outlets and a single three-link table on a ten-tick flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: Two counted outlets and a single three-link table on a ten-tick flight. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_linked_run_pays_the_same_three_addresses_and_preserves_all_carried_tasks
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds
import Theorems.Thm_APFSeeker_each_repetition_reaches_the_two_mixtures_in_the_original_three_key_service

set_option autoImplicit false

namespace Seeker.Join219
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

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

def plus : V3 := ⟨-3,0,-1⟩
def minus : V3 := ⟨-1,-2,-3⟩
def sense (q : V3) : ℤ := if (q.x+q.y+q.z)%4 < 2 then 1 else -1

def table : LinksQ := fun k p =>
  if k = 0 ∧ p = ⟨-2,0,-2⟩ then 2
  else if k = 1 ∧ p = ⟨-3,-1,-1⟩ then 1
  else if k = 1 ∧ p = plus then 3 else 0

def mix (s : ℤ) (v : Num4) : Num4 :=
  ⟨v.r-s*v.z,v.x+s*v.y,v.y-s*v.x,v.z+s*v.r⟩

def enter (v : Num4) := onlyAt site v
def march (k : Fin 3) := tickThrough k (table k)
def roundOn (f : V3 → Num4) := march 0 (march 2 (march 1 f))
def stream (v : Num4) := march 1 (roundOn (roundOn (roundOn (enter v))))
def both (J : Joint2) := tickSecondThrough 1 (table 1)
  (passage table (twiceQ table (onlyAtJ site site J)))
def one : Num4 := ⟨1,0,0,0⟩
def other : Num4 := ⟨0,0,1,0⟩
def mult (k : ℤ) (v : Num4) : Num4 := ⟨k*v.r,k*v.x,k*v.y,k*v.z⟩

end

end Seeker.Join219
