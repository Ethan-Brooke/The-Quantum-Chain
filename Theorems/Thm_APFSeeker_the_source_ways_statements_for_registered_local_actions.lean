/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_ways_statements_for_registered_local_actions
title: Source ways in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceWays146.lean and its original source and build records.
statement: Establishes source ways results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceWaysForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.TwoHomes145 (remote closed)

open APFPaper6.TwoWaysGrid (onlyAtJ madeF pairF)

namespace Seeker.SourceCut146

theorem selectedField (m : Seeker.Contact.Memory) (w s : Bool) :
    (doneRoom m w remote remote s (!s)).1.2 = onlyAtJ remote remote (part w s remoteJ) := by
  change madeF (!w) remote (!s) (madeF w remote s (closed m).1.2) = _
  rw [closedField,isolatePart,isolatePart]
  cases w <;> cases s <;> rfl

theorem sumOfAcquired (m : Seeker.Contact.Memory) (w : Bool) (p q : V3) :
    TwoWays.jadd ((doneRoom m w remote remote true false).1.2 p q)
      ((doneRoom m w remote remote false true).1.2 p q) = (closed m).1.2 p q := by
  change TwoWays.jadd ((doneRoom m w remote remote true (!true)).1.2 p q)
    ((doneRoom m w remote remote false (!false)).1.2 p q) = _
  rw [selectedField,selectedField,closedField]
  by_cases h : p = remote ∧ q = remote
  · simp only [onlyAtJ,if_pos h]; cases w <;> rfl
  · simp only [onlyAtJ,if_neg h]; rfl

theorem noSingleProduct (m : Seeker.Contact.Memory) :
    ¬ ∃ u v : V3 → Num4, (closed m).1.2 = pairF u v := by
  rintro ⟨u,v,eq⟩
  have localEq := congrFun (congrFun eq remote) remote
  rw [closedField] at localEq
  change remoteJ = TwoWays.pairOf _ _ at localEq
  have det := FieldLap130.detPair (u remote) (v remote)
  rw [← localEq] at det
  exact (by decide : FieldLap130.realDet remoteJ ≠ 0) det

theorem productBranch (m : Seeker.Contact.Memory) (s : Bool) :
    let left : Num4 := if s then ⟨1,0,0,0⟩ else ⟨0,0,1,0⟩
    let right : Num4 := if s then ⟨0,0,0,-16⟩ else ⟨0,16,0,0⟩
    (doneRoom m true remote remote s (!s)).1.2 = pairF (pulse left) (pulse right) := by
  intro left right
  rw [selectedField]
  funext p q
  by_cases hp : p = remote <;> by_cases hq : q = remote <;> cases s <;>
    simp [onlyAtJ,pairF,pulse,hp,hq,left,right] <;> rfl

theorem noIndependentSides (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (capacity : 6 ≤ cap C gTwo) (b : Bool) (m : Seeker.Contact.Memory) (w : Bool) :
    ¬ ∃ A B : Bool → Prop, ∀ s t,
      (A s ∧ B t) ↔ InClass C gTwo (FirstPairRecord.start site b m)
          ⟨gTwo,history w remote remote s t⟩ := by
  rintro ⟨A,B,both⟩
  have eq (s t : Bool) := (both s t).trans (trial C hc hr b m w remote remote s t).1
  have yes := (eq true false).2 ⟨⟨rfl,rfl,rfl⟩,capacity⟩
  have other := (eq false true).2 ⟨⟨rfl,rfl,rfl⟩,capacity⟩
  exact Bool.noConfusion (((eq true true).1 ⟨yes.1,other.2⟩).1.2.2)

end Seeker.SourceCut146
