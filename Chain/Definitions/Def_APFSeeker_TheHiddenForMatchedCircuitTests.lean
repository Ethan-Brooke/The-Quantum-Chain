/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheHiddenForMatchedCircuitTests
title: Hidden in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Hidden151.lean and its original source and build records.
statement: Consecutive states on each of the four switched E4 starts.
-/
import Theorems.Thm_APFSeeker_the_history_statements_for_held_modulator_states
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase input eight)

namespace Seeker.Hidden151

abbrev State := Fin 11 → Bool

def visible (s : State) (i : Fin 8) : Bool := s ⟨i.val, by omega⟩

def pack (s : Fin 8 → Bool) (x y z : Bool) (i : Fin 11) : Bool :=
  if h : i.val < 8 then s ⟨i.val,h⟩ else if i = 8 then x else if i = 9 then y else z

/-- All three hidden gates take two distinct sources in Sib's NOR grammar.
The third gate reads its own previous value. -/
def step (a : Bool) (s : State) : State :=
  pack (eightStep a (visible s))
    (nor2 (s 0) (s 9)) (nor2 (s 8) (s 10)) (nor2 (s 9) (s 10))

def held (p : Phase) : State := pack (eight p) false true false

def drive {n : Nat} (f : Bool → (Fin n → Bool) → Fin n → Bool) :
    List Bool → (Fin n → Bool) → Fin n → Bool
  | [], s => s
  | a :: w, s => drive f w (f a s)

/-- This covariance diagnostic clears one gate off the four held trajectories. -/
def cleared (p : Phase) : State := Function.update (held p) 9 false

def support (s : State) : Finset (Fin 11) := Finset.univ.filter fun i => s i = true

/-- Consecutive states on each of the four switched E4 starts. -/
def nativeAt (p : Phase) (t : Fin 5) : Fin 8 → Bool :=
  settle eightStep (!(input p)) t.val (eight p)

def changes {ι : Type*} (path : Phase → Fin 5 → ι → Bool) (p : Phase) (t : Fin 4) (i : ι) : Prop :=
  path p t.castSucc i ≠ path p t.succ i

instance {ι : Type*} (path : Phase → Fin 5 → ι → Bool) (p : Phase) (t : Fin 4) (i : ι) :
    Decidable (changes path p t i) := inferInstanceAs (Decidable (_ ≠ _))

def everChanges {ι : Type*} (path : Phase → Fin 5 → ι → Bool) (i : ι) : Prop :=
  ∃ (p : Phase) (t : Fin 4), changes path p t i

end Seeker.Hidden151
