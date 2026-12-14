/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_AFamilysStepDoneAlikeSideBySideOneMemberToOneAndKeepingOneOrientedMultiplicityAndAStepThatActsOnTheWholeDrawing
title: A family's step done alike, side by side, one member to one, and keeping one oriented multiplicity; and a
 step that acts on the whole drawing
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 06:49 ("Proceed"), on Sib's next item M6: draft v3's bridge F1 (a step of a
 family that keeps no record of its members is done to every member alike), worked as a derivation. Auditor 158 §1
 classed F1 as an unproved structural restriction. Used: the master's Drawing, once and omult (row 517); the
 packet's carry (ninth packet).
status: DEFINITIONS. Eight.
statement: in words. A family is a drawing of its members' marks (how often each is drawn). A family's step is a map
 of drawings.
 1. (DoneAlike) The step is done to every member alike: one map of marks carries every drawing.
 2. (SideBySide) The step on two parts drawn side by side is the two parts' steps side by side.
 3. (OneToOne) The step sends one member to one member.
 4. (KeepsOneOM) The step sends drawings of one oriented multiplicity to drawings of one oriented multiplicity.
 5. A control world: two rings, each with a mark and its twin (tw2 turns the second coordinate over); swapRing
    exchanges the rings, and respects the twin.
 6. (omSize) How many marks a drawing's oriented multiplicity counts, each sign counted.
 7. (wholeStep) A step that reads the whole drawing: it leaves a drawing whose oriented multiplicity counts at most
    one mark and its twin as it is, and exchanges the rings in any larger one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ADrawingCarriedByAMapOfMarksAndTheOccupantsOwnStepSetTheSideAndLetTheRingSettleOnARingAContextAndItsWays

set_option autoImplicit false

namespace APFSib.MobiusOccupant.FamilySteps

open APFOriented APFSib.MobiusOccupant.OwnSteps

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- 1. A family's step done to every member alike: one map of marks carries every drawing. -/
def DoneAlike (F : Drawing X → Drawing X) : Prop := ∃ φ : X → X, ∀ c, F c = carry φ c

/-- 2. The step on two parts side by side is the two parts' steps side by side. -/
def SideBySide (F : Drawing X → Drawing X) : Prop := ∀ c c', F (c + c') = F c + F c'

/-- 3. The step sends one member to one member. -/
def OneToOne (F : Drawing X → Drawing X) : Prop := ∀ x, ∃ y, F (once x) = once y

/-- 4. The step keeps one oriented multiplicity. -/
def KeepsOneOM (tw : X → X) (F : Drawing X → Drawing X) : Prop :=
  ∀ c c', omult tw c = omult tw c' → omult tw (F c) = omult tw (F c')

/-- 5. The control world's twin: the second coordinate turned over. -/
def tw2 (x : Bool × Bool) : Bool × Bool := (x.1, !x.2)

/-- 5. The control world's exchange of the two rings. -/
def swapRing (x : Bool × Bool) : Bool × Bool := (!x.1, x.2)

/-- 6. How many marks a drawing's oriented multiplicity counts, each sign counted. -/
def omSize (c : Drawing (Bool × Bool)) : ℕ := ∑ x, (omult tw2 c x).natAbs

/-- 7. A step that reads the whole drawing. -/
def wholeStep (c : Drawing (Bool × Bool)) : Drawing (Bool × Bool) :=
  if omSize c ≤ 2 then c else carry swapRing c

end APFSib.MobiusOccupant.FamilySteps
