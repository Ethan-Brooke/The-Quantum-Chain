/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_two_fields_differ_at_exactly_the_listed_positions_of_the_first_row
title: The nine corrections are obtained from the two exact six tick recursions on the entire grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The nine corrections are obtained from the two exact six tick recursions on the entire grid. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_linked_and_plain_fields_are_both_supported_on_the_twenty_seven_even_positions
import Definitions.Def_APFSeeker_TheNineCorrectionsToTheMovingRow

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

theorem inside (q : V3) (h : inRange q) : delta q = listAt q := by
  obtain ⟨x,y,z⟩ := q
  change (x = -2 ∨ x = 0 ∨ x = 2) ∧ (y = -2 ∨ y = 0 ∨ y = 2) ∧
    (z = -2 ∨ z = 0 ∨ z = 2) at h
  rcases h with ⟨rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl⟩ <;> rfl

theorem everywhere (q : V3) : delta q = listAt q := by
  by_cases h : inRange q
  · exact inside q h
  have e (L : LinksQ) (j : Joint2) : twiceQ L (onlyAtJ site site j) site q = zeroJ :=
    Classical.byContradiction fun n => h (box L j q n)
  have d : delta q = zeroJ.1 := by
    unfold delta rawAt flatAt
    rw [e,← plainFlight,impulse,e]
    rfl
  have nil (p : V3) (v : inRange p) (a : ℤ) : dotAt p q a = 0 :=
    if_neg (fun (eq : q = p) => h (eq.symm ▸ v))
  rw [d]
  unfold listAt
  rw [nil] <;> try solve | simp [inRange,site]
  rw [nil] <;> try solve | simp [inRange,site]
  rw [nil] <;> try solve | simp [inRange,site]
  rw [nil] <;> try solve | simp [inRange,site]
  rw [nil] <;> try solve | simp [inRange,site]
  rw [nil] <;> try solve | simp [inRange]
  rw [nil] <;> try solve | simp [inRange]
  rw [nil] <;> try solve | simp [inRange]
  rw [nil] <;> try solve | simp [inRange]
  rfl

end

end Seeker.Next218
