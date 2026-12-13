/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheIdentifyForModulatorIdentification
title: Identify in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Identify150.lean and its original source and build records.
statement: Replacing gate 0's internal source 8 by source 2 gives the same first four updates on every switched start. Reapplying the update to the held arrival excludes this alternative.
-/
import Theorems.Thm_APFSeeker_the_interface_statements_for_held_modulator_states
import Theorems.Thm_APFSeeker_the_the_original_eight_mark_half_turn_laws_statements_for_held_modulator_states
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Identify150

open LawsOfForm

open Seeker.Interface149 (eight input)

/-- Source zero is the external input; source i.succ is the output of gate i. -/
abbrev Source := Fin 9

abbrev Gate := Fin 8

abbrev Wiring := Gate → Source × Source

def sourceValue (a : Bool) (s : Gate → Bool) (j : Source) : Bool := Fin.cases a s j

def update (w : Wiring) (a : Bool) (s : Gate → Bool) (i : Gate) : Bool :=
  nor2 (sourceValue a s (w i).1) (sourceValue a s (w i).2)

def eightWiring : Wiring :=
  ![(0,8), (1,3), (1,4), (3,5), (0,7), (5,4), (2,8), (7,6)]

def agreesAtGate (u v : Source × Source) : Prop :=
  u = v ∨ u = (v.2, v.1)

instance (u v : Source × Source) : Decidable (agreesAtGate u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

def switched (p : Fin 4) : Bool := !(input p)

def reached (p : Fin 4) (t : Fin 5) : Gate → Bool :=
  settle eightStep (switched p) t.val (eight p)

/-- On each switched start we test the update through t=4, including the fixed arrival. -/
def matchesTraces (w : Wiring) : Prop :=
  ∀ p t, update w (switched p) (reached p t) = eightStep (switched p) (reached p t)

/-- Replacing gate 0's internal source 8 by source 2 gives the same first four
updates on every switched start. Reapplying the update to the held arrival
excludes this alternative. -/
def earlierAlternative (i : Gate) : Source × Source :=
  if i = 0 then (0,2) else eightWiring i

end Seeker.Identify150
