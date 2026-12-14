/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheStripTableForSourceAndReceivingCircuit
title: Strip table in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, StripTable152.lean and its original source and build records.
statement: An arithmetically sufficient label only on the specified sixteen cuts.
-/
import Theorems.Thm_APFSeeker_the_active_statements_for_matched_circuit_tests
import Definitions.Def_APFOccupant_TheStripsFormSettledToOneWayAndTheBillEpsilonForEachFormDrawnAndNothingElse
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

open APFMark.Inside (signZ)

open APFOccupant.StripRecord (settle)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Interface149 (Phase input eight)

open Seeker.Trace150 (expected)

open Seeker.Identify150 (switched)

namespace Seeker.StripTable152

abbrev Cut := Phase × Fin 4

abbrev Gates := Fin 8 → Bool

def observed (q : Cut) : Gates := expected q.1 (q.2.val + 1)

def ports (v : Gates) : ℤ × ℤ := (signZ (v 3), signZ (v 7))

/-- The published settle constructor can be composed in either direction. For
one fixed integer pair, every such word stays on its four orientations. -/
def orbit (x : ℤ × ℤ) : Phase → (ℤ × ℤ) :=
  ![x,(-x.2,x.1),(-x.1,-x.2),(x.2,-x.1)]

def walk : List Bool → (ℤ × ℤ) → (ℤ × ℤ)
  | [], x => x
  | s :: rest, x => walk rest (settle s x)

def advance (s : Bool) (p : Phase) : Phase := if s then p+1 else p+3

/-- Five cuts where the literal two output signs agree. -/
def largest : Fin 5 → Cut := ![(0,0),(0,1),(0,2),(3,2),(3,3)]

/-- An arithmetically sufficient label only on the specified sixteen cuts. -/
def tag (q : Cut) : Fin 5 :=
  (![![(0:Fin 5),1,2,0],![1,0,1,2],![3,4,0,1],![2,3,3,4]]) q.1 q.2

def code (q : Cut) : (ℤ × ℤ) × Fin 5 := (ports (observed q),tag q)

end Seeker.StripTable152
