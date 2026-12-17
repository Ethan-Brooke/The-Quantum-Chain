/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_second_flight_changes_exactly_three_sites_in_the_first_row
title: The reached first row differs from the flat row by one imaginary and two real terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The reached first row differs from the flat row by one imaginary and two real terms. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_links_act_only_at_their_endpoints_and_miss_the_first_flight

set_option autoImplicit false

namespace Seeker.Link217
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

theorem atPoint (b : Bool) (q : V3) :
    packet b q = toC (passage (links b) (fly impulse) site q).1 ∧
    actual true 2 q = toC (fly (fly impulse) site q).1 := by
  change toC (twiceQ (links b) served.1.2 site q).1 = _ ∧
    toC (fly (fly served.1.2) site q).1 = _
  rw [ground,twiceQ,first]
  exact ⟨rfl,rfl⟩

theorem upper (b : Bool) :
    (passage (links b) (fly impulse) site (highOut b)).1 =
      ⟨0,if b then -8 else 8,0,0⟩ ∧
    (fly (fly impulse) site (highOut b)).1 = ⟨0,if b then 8 else -8,0,0⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem lower (b j : Bool) :
    (passage (links b) (fly impulse) site (lowOut j)).1 = ⟨0,0,-8,0⟩ ∧
    (fly (fly impulse) site (lowOut j)).1 = ⟨0,0,8,0⟩ := by
  cases b <;> cases j <;> exact ⟨rfl,rfl⟩

theorem away (b : Bool) (q : V3) (u : q ≠ highOut b)
    (v : q ≠ lowOut true) (w : q ≠ lowOut false) :
    packet b q = actual true 2 q := by
  rw [(atPoint b q).1,(atPoint b q).2]
  by_cases h : flag b q ∨ flag b (behind 0 q)
  · rcases locations b q h with rfl | e | e | e | rfl | rfl
    · cases b <;> rfl
    · exact (v e).elim
    · exact (w e).elim
    · exact (u e).elim
    · cases b <;> rfl
    · cases b <;> rfl
  rw [off b _ _ _ (fun k => h (.inl k)) (fun k => h (.inr k))]

theorem decompose (b : Bool) :
    packet b = actual true 2 + spot (highOut b) (-16*I*polarity b,0) +
      spot (lowOut true) (0,-16) + spot (lowOut false) (0,-16) := by
  funext q
  by_cases u : q = highOut b
  · subst q
    rw [(atPoint b _).1,Pi.add_apply,Pi.add_apply,Pi.add_apply,(atPoint b _).2,
        (upper b).1,(upper b).2]
    cases b <;> norm_num [spot,highOut,lowOut,toC,polarity,Prod.mk_add_mk] <;>
      ring
  have aux (j : Bool) (e : q = lowOut j) :
      packet b q = actual true 2 q + (0,-16) := by
    subst q
    rw [(atPoint b _).1,(atPoint b _).2,(lower b j).1,(lower b j).2]
    norm_num [toC,Prod.mk_add_mk]
  by_cases v : q = lowOut true
  · have ne : q ≠ lowOut false := v ▸ (by decide : lowOut true ≠ lowOut false)
    simp [spot,u,ne,aux true v,if_pos v]
  by_cases w : q = lowOut false
  · simp [spot,u,v,aux false w,if_pos w]
  simp [spot,u,v,w,away b q u v w]

end

end Seeker.Link217
