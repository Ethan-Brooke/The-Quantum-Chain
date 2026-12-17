/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_linked_and_plain_fields_are_both_supported_on_the_twenty_seven_even_positions
title: The same six typed steps constrain each coordinate to minus two, zero or two for every table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The same six typed steps constrain each coordinate to minus two, zero or two for every table. The links are supplied at launch in the existing quarter-turn interpretation.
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

theorem priorPoint {k : Fin 3} {F : JField} {q : V3} {L : LinksQ}
    (h : tickSecondThrough k (L k) F site q ≠ zeroJ) :
    ∃ p, (p = behind k q ∨ p = ahead k q) ∧ F site p ≠ zeroJ := by
  by_cases a : F site (behind k q) = zeroJ
  · refine ⟨_,Or.inr rfl,fun b => h ?_⟩
    have e : MarkWorld.relay zeroJ.1 = zeroJ.1 := rfl
    have u (n : ZMod 4) : iPow n zeroJ.1 = zeroJ.1 :=
      Function.iterate_fixed (show iTurn zeroJ.1 = zeroJ.1 from rfl) n.val
    simp only [tickSecondThrough,tickThrough,a,b, show zeroJ.2 = zeroJ.1 from rfl,e,u]
    rfl
  exact ⟨_,Or.inl rfl,a⟩

theorem priorCube {L : LinksQ} {q : V3} {F : JField}
    (h : passage L F site q ≠ zeroJ) :
    ∃ p, F site p ≠ zeroJ ∧
      (p.x = q.x - 1 ∨ p.x = q.x + 1) ∧
      (p.y = q.y - 1 ∨ p.y = q.y + 1) ∧ (p.z = q.z - 1 ∨ p.z = q.z + 1) := by
  obtain ⟨r,er,u⟩ := priorPoint (L := L) (k := 0) h
  obtain ⟨s,es,v⟩ := priorPoint (L := L) (k := 2) u
  obtain ⟨p,ep,w⟩ := priorPoint (L := L) (k := 1) v
  refine ⟨p,w,?_⟩
  rcases er with rfl|rfl <;> rcases es with rfl|rfl <;> rcases ep with rfl|rfl <;>
    simp [ahead,behind]

theorem box (L : LinksQ) (J : Joint2) (q : V3)
    (h : twiceQ L (onlyAtJ site site J) site q ≠ zeroJ) :
    (q.x = -2 ∨ q.x = 0 ∨ q.x = 2) ∧ (q.y = -2 ∨ q.y = 0 ∨ q.y = 2) ∧
      (q.z = -2 ∨ q.z = 0 ∨ q.z = 2) := by
  obtain ⟨r,u,x,y,z⟩ := priorCube h
  obtain ⟨p,v,a,b,c⟩ := priorCube u
  have hp : p = site := by
    by_contra ne
    exact v (by simp [onlyAtJ,ne])
  subst p
  simp only [site] at a b c
  exact ⟨by omega,by omega,by omega⟩

theorem plainFlight : twiceQ (fun _ _ => 0) impulse = fly (fly impulse) := by
  simp only [twiceQ,passage,plain,fly]

end

end Seeker.Next218
