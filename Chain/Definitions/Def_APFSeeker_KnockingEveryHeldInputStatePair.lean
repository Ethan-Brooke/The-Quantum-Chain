/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_KnockingEveryHeldInputStatePair
title: A repeatable change of input from every stable state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The input, step and iteration in row 1527. The condition on all fixed starts is stated separately from the four selected starts.
statement: A flipped input, held constant, eventually leaves a stable state from each fixed start. No time bound, transient order or exact number of held states is prescribed.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

def settles {n : ℕ} (w : Net n) : Prop :=
  ∀ (a : Bool) (z : Fin n → Bool), step w a z = z →
    ∃ t : ℕ, step w (!a) (run w (!a) z t) = run w (!a) z t

def turns {n : ℕ} (w : Net n) : Prop :=
  ∃ h : Fin 4 → Fin n → Bool, ∃ p q : Fin n,
    Halves w h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ HalfTurn w h

def binary {n : ℕ} (w : Net n) : Prop := ∀ i, (w i).card ≤ 2

end Seeker.Force184
