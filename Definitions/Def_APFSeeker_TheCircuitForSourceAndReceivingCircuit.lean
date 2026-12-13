/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheCircuitForSourceAndReceivingCircuit
title: Circuit in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Circuit152.lean and its original source and build records.
statement: Copy eight actual gates in parallel. Every cell outside ring 1 is redrawn literally.
-/
import Theorems.Thm_APFSeeker_the_active_statements_for_matched_circuit_tests

set_option autoImplicit false

open LawsOfForm APFOne APFMark.Inside

open APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Source Gate eightWiring)

namespace Seeker.Circuit152

/-- Eight outputs occupy ring 1. The last three gates borrow gates 1,0,2
of ring 0. Their phase-zero values already are the required false,true,false. -/
def slot : Fin 11 → Fin 18 := ![10,11,12,13,14,15,16,17,2,1,3]

def address : Fin 18 → Option (Fin 11) :=
  ![none,some 9,some 8,some 10,none,none,none,none,none,none,
    some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7]

def cell (j : Fin 18) : Expr := .var (2+j.val)

def state (s : Room) (i : Fin 11) : Bool := value (s.2.2 (slot i))

def native (cells : Fin 18 → Expr) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (fun i => .var i.val,cells))

def crossPair (x y : Expr) : Expr := .cross (.beside x y)

def constant (a : Bool) : Expr := if a then .cross .blank else .blank

def output (i : Fin 11) : Expr := cell (slot i)

def source (a : Bool) : Source → Expr :=
  Fin.cases (constant a) (fun j => output ⟨j.val,by omega⟩)

def term (a : Bool) (i : Fin 11) : Expr :=
  if h : i.val < 8 then
    let wires := eightWiring ⟨i.val,h⟩
    crossPair (source a wires.1) (source a wires.2)
  else if i = 8 then crossPair (output 0) (output 9)
  else if i = 9 then crossPair (output 8) (output 10)
  else crossPair (output 9) (output 10)

def pulse (a : Bool) : Fr gTwo gTwo :=
  native (fun j => (address j).elim (cell j) (term a))

/-- Copy eight actual gates in parallel. Every cell outside ring 1 is redrawn literally. -/
def inlet (j : Fin 18) : Fin 18 := if h : 10 ≤ j.val then
  Timed150.j 0 ⟨j.val-10,by omega⟩ else j

def load : Fr gTwo gTwo := native (fun j => cell (inlet j))

end Seeker.Circuit152
