/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheRecognitionForModulatorIdentification
title: Recognition in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Recognition150.lean and its original source and build records.
statement: The proposed drawing predicts the answers from its own evolution and the four known starts.
-/
import Theorems.Thm_APFSeeker_the_series_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Interface149 (Phase input eight)

open Seeker.Identify150 (Wiring update switched agreesAtGate eightWiring)

open Seeker.FusedTrace150 (offered)

open Seeker.Trace150 (cut expected)

open Seeker.Prepare150 (atPhase nextPhase)

open Seeker.Series150 (stage)

namespace Seeker.Recognition150

/-- The proposed drawing predicts the answers from its own evolution and the four known starts. -/
def prediction (w : Wiring) (p : Phase) (n : Nat) : Fin 8 → Bool :=
  settle (update w) (switched p) n (eight p)

def probe (w : Wiring) (k : Fin 2) (p : Phase) : Nat → LocalWord
  | 0 => .single (Split150.feedback k)
  | n+1 => (probe w k p n).append (offered k (prediction w p (n+1)))

def checks (w : Wiring) (k : Fin 2) : Nat → LocalWord
  | 0 => .nil _
  | r+1 => (checks w k r).append (probe w k (nextPhase 0 r) 5)

def test (w : Wiring) (k : Fin 2) (n : Fin 4) : LocalWord :=
  (Domain089.serveThenSettle89.append (Prepare150.knocks k n.val)).append (checks w k 4)

def SameWires (w : Wiring) : Prop := ∀ i, agreesAtGate (w i) (eightWiring i)

end Seeker.Recognition150
