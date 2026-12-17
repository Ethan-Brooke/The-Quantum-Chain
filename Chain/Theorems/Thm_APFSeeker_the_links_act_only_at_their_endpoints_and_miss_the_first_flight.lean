/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_links_act_only_at_their_endpoints_and_miss_the_first_flight
title: The first three ticks are unchanged and only the endpoints of three edges need a second check
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The first three ticks are unchanged and only the endpoints of three edges need a second check. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSignedEdgesOfTheOriginalQuarterTurnTrial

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

theorem plain (k : Fin 3) (F : JField) :
    tickSecondThrough k (fun _ => 0) F = tickSecond k F := by
  funext p q
  simp only [tickSecondThrough,tickThrough,neg_zero]
  rfl

theorem off (b : Bool) (F : JField) (p q : V3)
    (h : ¬flag b q) (k : ¬flag b (behind 0 q)) :
    passage (links b) F p q = fly F p q := by
  have t : links b 1 = fun _ => 0 := by funext; simp [links]
  have v : links b 2 = fun _ => 0 := by funext; simp [links]
  have e : links b 0 q = 0 := by simp [links,h]
  have g : links b 0 (behind 0 q) = 0 := by simp [links,k]
  rw [passage,t,v,plain,plain]
  simp only [tickSecondThrough,tickThrough,e,g,neg_zero]
  rfl

theorem locations (b : Bool) (q : V3) (h : flag b q ∨ flag b (behind 0 q)) :
    q = behind 0 (highOut b) ∨ q = lowOut true ∨ q = lowOut false ∨
    q = highOut b ∨ q = ahead 0 (lowOut true) ∨ q = ahead 0 (lowOut false) := by
  rcases h with (h | h | h) | (h | h | h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (by rw [← forth 0 q,h,forth]))))
  · exact .inr (.inr (.inr (.inr (.inl (by rw [← h,forth])))))
  · exact .inr (.inr (.inr (.inr (.inr (by rw [← h,forth])))))

theorem first (b : Bool) : passage (links b) impulse = fly impulse := by
  funext p q
  by_cases n : p = site
  · subst p
    by_cases h : flag b q ∨ flag b (behind 0 q)
    · rcases locations b q h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl
    exact off b _ _ _ (fun k => h (.inl k)) (fun k => h (.inr k))
  have t : links b 1 = fun _ => 0 := by funext; simp [links]
  have v : links b 2 = fun _ => 0 := by funext; simp [links]
  rw [passage,t,v,plain,plain]
  have z : ∀ l : ZMod 4, iPow l ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := by
    intro l
    fin_cases l <;> rfl
  have z' : MarkWorld.relay ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := rfl
  simp only [tickSecondThrough,tickThrough,fly,tickSecond,tickField,impulse,onlyAtJ,n,
    false_and,if_false,zeroJ,z',z]
  rfl

end

end Seeker.Link217
