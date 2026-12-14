/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_pairs_statements_for_held_modulator_states
title: Pairs in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, Pairs149.lean and its original source and build records.
statement: Each canonical pair of output bits names exactly one held input and circuit state.
-/
import Definitions.Def_APFSeeker_ThePairsForHeldModulatorStates

set_option autoImplicit false

namespace Seeker.Pairs149

open Seeker.ExactFour149

private theorem fixedPhase (p : Fin 4) : fixed (phaseRoom p) :=
  (allHeld _ _).mpr ⟨p,rfl,rfl⟩

private theorem phaseOf {x : Room} (h : fixed x) : ∃ p : Fin 4, x = phaseRoom p := by
  obtain ⟨p,ha,hs⟩ := (allHeld x.1 x.2).mp h
  exact ⟨p,Prod.ext ha hs⟩

private theorem eqPhase {p q : Fin 4} (h : phaseRoom p = phaseRoom q) : p = q :=
  (readPair p q).mp (congrArg (fun x : Room => (x.2 3,x.2 0)) h)

private theorem onPhases (i j : Fin 7) :
    separates i j ↔ ∀ p q : Fin 4, held p i = held q i → held p j = held q j → p = q := by
  constructor
  · intro h p q hi hj
    exact eqPhase (h _ _ (fixedPhase p) (fixedPhase q) hi hj)
  · intro h x y hx hy
    obtain ⟨p,rfl⟩ := phaseOf hx
    obtain ⟨q,rfl⟩ := phaseOf hy
    exact fun hi hj => congrArg phaseRoom (h p q hi hj)

private theorem classify : ∀ i j : Fin 7,
    (∀ p q : Fin 4, held p i = held q i → held p j = held q j → p = q) ↔
      ((i = 3 ∨ i = 6) ∧ (j = 0 ∨ j = 4)) ∨
      ((i = 0 ∨ i = 4) ∧ (j = 3 ∨ j = 6)) := by decide +kernel

/-- All held inputs and states are separated precisely by one mark from each pair. -/
theorem pairIff (i j : Fin 7) :
    separates i j ↔
      ((i = 3 ∨ i = 6) ∧ (j = 0 ∨ j = 4)) ∨
      ((i = 0 ∨ i = 4) ∧ (j = 3 ∨ j = 6)) :=
  (onPhases i j).trans (classify i j)

/-- Every single mark has two different held input/state pairs giving the same reading. -/
theorem noSingle (i : Fin 7) : ∃ x y : Room, fixed x ∧ fixed y ∧ x ≠ y ∧ x.2 i = y.2 i := by
  have pick : ∀ j : Fin 7, ∃ p q : Fin 4, p ≠ q ∧ held p j = held q j := by decide +kernel
  obtain ⟨p,q,ne,same⟩ := pick i
  exact ⟨phaseRoom p,phaseRoom q,fixedPhase p,fixedPhase q,fun e => ne (eqPhase e),same⟩

theorem complementary {x : Room} (hx : fixed x) :
    x.2 6 = !(x.2 3) ∧ x.2 4 = !(x.2 0) := by
  obtain ⟨p,rfl⟩ := phaseOf hx
  exact (by decide +kernel : ∀ t : Fin 4,
    held t 6 = !(held t 3) ∧ held t 4 = !(held t 0)) p

/-- Every separating read is the canonical pair up to crossing and order. -/
theorem readingUpToCrossing (i j : Fin 7) (h : separates i j) :
    (∃ c d : Bool, ∀ x : Room, fixed x → x.2 i = Bool.xor c (x.2 3) ∧ x.2 j = Bool.xor d (x.2 0)) ∨
    (∃ c d : Bool, ∀ x : Room, fixed x → x.2 i = Bool.xor c (x.2 0) ∧ x.2 j = Bool.xor d (x.2 3)) := by
  have phases : ∀ i j : Fin 7,
      (((i = 3 ∨ i = 6) ∧ (j = 0 ∨ j = 4)) ∨
       ((i = 0 ∨ i = 4) ∧ (j = 3 ∨ j = 6))) →
      (∃ c d : Bool, ∀ p : Fin 4, held p i = Bool.xor c (held p 3) ∧ held p j = Bool.xor d (held p 0)) ∨
      (∃ c d : Bool, ∀ p : Fin 4, held p i = Bool.xor c (held p 0) ∧ held p j = Bool.xor d (held p 3)) := by
    decide +kernel
  rcases phases i j ((pairIff i j).mp h) with ⟨c,d,law⟩ | ⟨c,d,law⟩
  · left
    refine ⟨c,d,?_⟩
    intro x hx
    obtain ⟨p,rfl⟩ := phaseOf hx
    exact law p
  · right
    refine ⟨c,d,?_⟩
    intro x hx
    obtain ⟨p,rfl⟩ := phaseOf hx
    exact law p

/-- Each canonical pair of output bits names exactly one held input and circuit state. -/
theorem uniqueFixed (a b : Bool) : ∃! x : Room, fixed x ∧ x.2 3 = a ∧ x.2 0 = b := by
  have all : ∀ c d : Bool, ∃ p : Fin 4, held p 3 = c ∧ held p 0 = d := by decide +kernel
  obtain ⟨p,h3,h0⟩ := all a b
  refine ⟨phaseRoom p,⟨fixedPhase p,h3,h0⟩,?_⟩
  rintro y ⟨hy,e3,e0⟩
  exact ((pairIff 3 0).mpr (by decide)) _ _ hy (fixedPhase p) (e3.trans h3.symm) (e0.trans h0.symm)

end Seeker.Pairs149
