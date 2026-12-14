/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheMonitorForSourceAndReceivingCircuit
title: Monitor in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Monitor152.lean and its original source and build records.
statement: Defines monitor data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_circuit_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_recognition_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (switched Wiring)

open Seeker.Recognition150 (prediction)

open Seeker.Interface149 (Phase)

open Seeker.Trial150 (LocalWord)

open Seeker.Circuit152 (pulse state)

namespace Seeker.Monitor152

def flight (a : Bool) (s : Room) : Nat → Room
  | 0 => s
  | n+1 => act (pulse a) (flight a s n)

def guards (w : Wiring) (p : Phase) (scratch : Form) : Nat → LocalWord
  | 0 => .nil _
  | n+1 => (guards w p scratch n).append (.cons (pulse (switched p))
      (Trace150.scan 1 (prediction w p (n+1)) scratch Trace150.gates))

def reached (s : Room) : Nat → Room
  | 0 => s
  | r+1 => flight (switched (Prepare150.nextPhase 0 r)) (reached s r) 5

def schedule (w : Wiring) (scratch : Form) : Nat → LocalWord
  | 0 => .nil _
  | r+1 => (schedule w scratch r).append (guards w (Prepare150.nextPhase 0 r) scratch 5)

end Seeker.Monitor152
