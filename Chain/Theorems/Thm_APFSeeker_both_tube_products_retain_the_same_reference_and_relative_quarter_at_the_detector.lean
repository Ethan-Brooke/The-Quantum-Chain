/-
APF Foundation Ledger — private research, Seeker 228
name: APFSeeker_both_tube_products_retain_the_same_reference_and_relative_quarter_at_the_detector
title: Both complete products carry the same two first-column readings and opposite complete-row guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 563 target 1a, Tube038, Seeker 226 and 227.
statement: Both complete products carry the same two first-column readings and opposite complete-row guards. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheUnprefixedProductAndTheTwoLinkedDetectorPaths

set_option autoImplicit false

namespace Seeker.Return228

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)
open Seeker.Trial142 (clock tick served reached context flight)
open APFPaper6.TwoWays (firstOpen gainFirst)
open Seeker.Native142 (slice)
open Seeker.Tube226
open Seeker.Domain089 (afterService89 context89)
open APFPaper5.K1.SideAndRing (held)

open APFSib.Place (toC)
theorem first (b : Bool) (k : Fin 2) (a : Bool) :
    Executes stepQO (get (loc a) a) (fork b k) (selected b k a) ∧
    (selected b k a).1.1.2 = slice (exitSide b a) := by
  have startField : (launched b k).1.2 = slice (input b) := by
    change onlyAtJ site site (kept b) = _
    funext p q
    by_cases e : q = site <;> simp [onlyAtJ,slice,input,e]
  have f : (fork b k).1.1.2 = slice (stepOne b) := by
    change tickFirstThrough 1 (T 1) (launched b k).1.2 = _
    rw [startField,Native142.sliceTick]
    rfl
  refine ⟨(getIff _ _ _ _).mpr ⟨?_,rfl⟩,extract _ _ f _ _⟩
  change TwoWaysGrid.openFirstAt (loc a) a (fork b k).1.1.2
  rw [f,sliceOpen]
  cases b <;> cases a <;> simp only [firstOpen] <;> decide +kernel

theorem fields (b : Bool) (k : Fin 2) (a : Bool) :
    (hit b k a).1.1.2 = slice (flow 1 (exitSide b a) 5) ∧
    (hit b k a).1.2.1 = T := by
  have l : (selected b k a).1.2.1 = T := rfl
  have e := (travel 1 5 (selected b k a)).2.2.2.2
  exact ⟨field 1 5 (selected b k a) _ (first b k a).2 l,(congrArg Prod.fst e).trans l⟩

theorem joint (b a : Bool) : flow 1 (exitSide b a) 5 focus =
    if b then
      (if a then (⟨4,0,4,4⟩,⟨4,0,4,4⟩) else (⟨4,0,-4,-4⟩,⟨0,-4,-4,4⟩))
    else (if a then (⟨4,0,0,0⟩,⟨4,0,0,0⟩) else (⟨4,0,0,0⟩,⟨0,-4,0,0⟩)) := by
  cases b <;> cases a <;> decide +kernel

theorem actual (b : Bool) (k : Fin 2) (a : Bool) :
    let j := (hit b k a).1.1.2 focus site
    toC j (0,0) = 4 ∧ toC j (1,0) = (if a then 4 else -4 * Complex.I) := by
  have e : (hit b k a).1.1.2 focus site = flow 1 (exitSide b a) 5 focus := by
    rw [(fields b k a).1]
    simp [slice]
  dsimp only
  rw [e,joint]
  cases b <;> cases a <;> constructor <;> apply Complex.ext <;> norm_num [toC,APFSib.Place.cpart]

theorem atPort (b a : Bool) : flow 1 (exitSide b a) 6 pickup =
    if b then
      (if a then (⟨0,0,0,0⟩,⟨4,-4,8,0⟩) else (⟨-4,4,8,0⟩,⟨0,0,0,0⟩))
    else (if a then (⟨0,0,0,0⟩,⟨4,-4,0,0⟩) else (⟨-4,4,0,0⟩,⟨0,0,0,0⟩)) := by
  cases b <;> cases a <;> decide +kernel

theorem detector (b : Bool) (k : Fin 2) (a d : Bool) :
    runsQO (make pickup d) (reached 1 (hit b k a)) ↔ d = (!a) := by
  obtain ⟨f,l⟩ := fields b k a
  change TwoWaysGrid.openFirstAt pickup d
    (tickFirstThrough 1 ((hit b k a).1.2.1 1) (hit b k a).1.1.2) ↔ _
  rw [l,f,Native142.sliceTick,sliceOpen]
  change firstOpen d (flow 1 (exitSide b a) 6 pickup) ↔ _
  rw [atPort]
  cases b <;> cases a <;> cases d <;> simp only [firstOpen] <;> decide

theorem portRun (b : Bool) (k : Fin 2) (a d : Bool) (y : StQ gTwo) :
    Executes stepQO (ask d) (hit b k a) y ↔ d = (!a) ∧ y = terminal d (hit b k a) := by
  have startRun := Trial142.flightRun 1 (hit b k a)
  have lastRun := (travel 1 2 (actQO (make pickup d) (reached 1 (hit b k a)))).1
  constructor
  · intro e
    obtain ⟨u,prev,r⟩ := (executes_append stepQO ((flight 1).append (get pickup d))
      (fly 1 2) _ _).mp e
    obtain ⟨v,t,m⟩ := (executes_append stepQO (flight 1) (get pickup d) _ _).mp prev
    have eq := Trial142.uniqueEnd _ t startRun
    subst v
    obtain ⟨g,h⟩ := (getIff _ _ _ _).mp m
    subst u
    exact ⟨(detector b k a d).mp g,Trial142.uniqueEnd _ r lastRun⟩
  · rintro ⟨g,rfl⟩
    have r := (getIff (reached 1 (hit b k a)) _ pickup d).mpr
      ⟨(detector b k a d).mpr g,rfl⟩
    exact join (join startRun r) lastRun

end Seeker.Return228
