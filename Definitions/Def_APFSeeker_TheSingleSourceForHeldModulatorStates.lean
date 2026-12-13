/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_TheSingleSourceForHeldModulatorStates
title: Single source in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, SingleSource149.lean and its original source and build records.
statement: none is the external input. some i is the value at internal mark i.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace Seeker.SingleSource149

/-- none is the external input. some i is the value at internal mark i. -/
abbrev Source (n : Nat) := Option (Fin n)

abbrev Wiring (n : Nat) := Fin n → Source n × Source n

def pulse {n : Nat} (j : Source n) (k : Source n) : Bool := decide (k = j)

def evaluate {n : Nat} (w : Wiring n) (s : Source n → Bool) (i : Fin n) : Bool :=
  LawsOfForm.nor2 (s (w i).1) (s (w i).2)

def lift {n : Nat} (r : Equiv.Perm (Fin n)) : Source n → Source n := Option.map r

def SameEntries {α : Type} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def PreservesWiring {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, SameEntries (lift r (w i).1) (lift r (w i).2) (w (r i)).1 (w (r i)).2

def OnSingleSources {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, evaluate w ((pulse j) ∘ lift r) i = evaluate w (pulse j) (r i)

def OnAllStates {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n)) : Prop :=
  ∀ (s : Source n → Bool) i, evaluate w (s ∘ lift r) i = evaluate w s (r i)

end Seeker.SingleSource149
