/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheHiddenForModulatorIdentification
title: Hidden in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Hidden150.lean and its original source and build records.
statement: Input commands act in their listed order, one primitive update per command.
-/
import Theorems.Thm_APFSeeker_the_history_statements_for_held_modulator_states

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase input eight)

namespace Seeker.Hidden150

abbrev State := Fin 9 → Bool

/-- The first eight addresses keep their old labels, inputs and updates. -/
def visible (s : State) (i : Fin 8) : Bool := s i.castSucc

/-- The additional address reads old gates 1 and 2 in the same synchronous update.
No original gate reads the additional address. -/
def step (a : Bool) (s : State) : State :=
  Fin.snoc (eightStep a (visible s)) (nor2 (s 1) (s 2))

def held (p : Phase) : State :=
  Fin.snoc (eight p) (nor2 (eight p 1) (eight p 2))

/-- Input commands act in their listed order, one primitive update per command. -/
def drive {n : Nat} (f : Bool → (Fin n → Bool) → Fin n → Bool) :
    List Bool → (Fin n → Bool) → Fin n → Bool
  | [], s => s
  | a :: w, s => drive f w (f a s)

def support (s : State) : Finset (Fin 9) := Finset.univ.filter (fun i => s i = true)

end Seeker.Hidden150
