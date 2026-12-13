/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheSwitchForFieldContributionsAndSourceChanges
title: Switch in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Switch158.lean and its original source and build records.
statement: Operation specified by a set of two ordinary native words.
-/
import Theorems.Thm_APFSeeker_the_clock_statements_for_field_contributions_and_source_changes

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Trial150 (Complete LocalWord)

open Seeker.Signal152 (target loaded delivered)

open Seeker.Clock158 (preflight arrival)

open Seeker.NativeFlight134 (flight)

namespace Seeker.Switch158

/-- A physical positive tap at one of the two fixed addresses, then six routing
ticks and the fixed flight. The source setting is not an argument. -/
def leaf (wiring : Bool → Bool) (address : Bool) : LocalWord :=
  ((target (Gate157.port address)).append (preflight (wiring address))).append flight

/-- Operation specified by a set of two ordinary native words. -/
def relation (wiring : Bool → Bool) (s z : Room) : Prop :=
  ∃ address : Bool, Executes step (leaf wiring address) s z

def fullWord (n : Fin 4) (sender : Bool) (wiring : Bool → Bool) (address : Bool) : LocalWord :=
  (((loaded n sender).append (target (Gate157.port address))).append (preflight (wiring address))).append flight

def Matched (s : Room) (sender : Bool) : Prop :=
  ∀ a z, Executes step (target (Gate157.port a)) s z ↔ a = sender ∧ z = s

end Seeker.Switch158
