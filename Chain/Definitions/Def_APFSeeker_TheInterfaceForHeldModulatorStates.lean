/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_TheInterfaceForHeldModulatorStates
title: Interface in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, Interface149.lean and its original source and build records.
statement: Each command supplies an input and an arbitrary number of extra waiting ticks after the original four ticks. The log contains both output bits at each command boundary.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace Seeker.Interface149

open LawsOfForm

abbrev Phase := Fin 4

def input (p : Phase) : Bool := decide (p.val % 2 = 1)

def bits (s : Fin 8 → Bool) : Bool × Bool := (s 3, s 7)

/-- Original E4 states in driven order, starting with outputs (true,false). -/
def eight : Phase → Fin 8 → Bool :=
  ![![true,false,false,true,false,false,true,false],
    ![false,true,false,true,false,false,false,true],
    ![false,false,true,false,true,false,false,true],
    ![false,false,true,false,false,true,true,false]]

def command (a : Bool) (p : Phase) : Phase := if a = input p then p else p + 1

/-- Each command supplies an input and an arbitrary number of extra waiting ticks after
the original four ticks. The log contains both output bits at each command boundary. -/
abbrev Command := Bool × Nat

def log {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (read : (Fin n → Bool) → Bool × Bool) : List Command → (Fin n → Bool) → List (Bool × Bool)
  | [], s => [read s]
  | (a, extra) :: w, s =>
    read s :: log step read w (settle step a (4 + extra) s)

def phaseLog (read : Phase → Bool × Bool) : List Command → Phase → List (Bool × Bool)
  | [], p => [read p]
  | (a, _) :: w, p => read p :: phaseLog read w (command a p)

end Seeker.Interface149
