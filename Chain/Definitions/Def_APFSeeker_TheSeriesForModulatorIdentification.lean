/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheSeriesForModulatorIdentification
title: Series in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Series150.lean and its original source and build records.
statement: Equality with the responses at the physically reached cuts identifies E4 in the declared grammar.
-/
import Theorems.Thm_APFSeeker_the_result_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_fused_trace_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open APFMark.Inside (sideAt twoModulators)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord home launch Complete)

open Seeker.Prepare150 (atPhase nextPhase)

open Seeker.Interface149 (Phase input eight)

open Seeker.Trace150 (cut)

open Seeker.Domain089 (serveThenSettle89 context89)

namespace Seeker.Series150

/-- All four rounds use the same receiver and fixed tests on its native gate wires. -/
def rounds (k : Fin 2) (p : Phase) : Nat → LocalWord
  | 0 => .nil _
  | r+1 => (rounds k p r).append (FusedTrace150.trace k (nextPhase p r) 5)

def stage (k : Fin 2) (s : Room) : Nat → Room
  | 0 => s
  | r+1 => cut k (stage k s r) 5

/-- Equality with the responses at the physically reached cuts identifies E4 in the declared grammar. -/
def Fits (w : Identify150.Wiring) (k : Fin 2) (s : Room) : Prop :=
  ∀ (p : Phase) (t : Fin 5) (g : Fin 8),
    Identify150.update w (Identify150.switched p) (Identify150.reached p t) g =
      value ((cut k (stage k s p.val) (t.val+1)).2.2 (Timed150.j k g))

def serial (k : Fin 2) (n : Fin 4) : LocalWord :=
  (serveThenSettle89.append (Prepare150.knocks k n.val)).append (rounds k 0 4)

end Seeker.Series150
