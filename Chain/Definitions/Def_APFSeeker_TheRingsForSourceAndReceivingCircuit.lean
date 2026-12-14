/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheRingsForSourceAndReceivingCircuit
title: Rings in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Rings152.lean and its original source and build records.
statement: Defines rings data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_ring_test_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_active_statements_for_matched_circuit_tests

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFMark.Inside (readsCell)

open APFMark.Wired

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Prepare150 (atPhase reached)

open Seeker.Domain089 (context89 serveThenSettle89)

namespace Seeker.Rings152

def first (a : Wiring) (k : Fin 2) (n : Fin 4) : LocalWord :=
  serveThenSettle89.append (offer a k n)

def both (a d : Wiring) (k l : Fin 2) (n m : Fin 4) : LocalWord :=
  (first a k n).append (offer d l m)

end Seeker.Rings152
