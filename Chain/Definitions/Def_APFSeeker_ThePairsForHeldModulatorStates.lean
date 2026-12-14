/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_ThePairsForHeldModulatorStates
title: Pairs in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, Pairs149.lean and its original source and build records.
statement: Defines pairs data for held modulator states, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_exact_four_statements_for_held_modulator_states

set_option autoImplicit false

namespace Seeker.Pairs149

open Seeker.ExactFour149

abbrev Room := Bool × State

def fixed (x : Room) : Prop := step x.1 x.2 = x.2

def separates (i j : Fin 7) : Prop :=
  ∀ x y : Room, fixed x → fixed y → x.2 i = y.2 i → x.2 j = y.2 j → x = y

def phaseRoom (p : Fin 4) : Room := (input p, held p)

end Seeker.Pairs149
