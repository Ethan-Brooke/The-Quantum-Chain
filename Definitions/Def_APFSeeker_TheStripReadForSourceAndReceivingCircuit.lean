/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheStripReadForSourceAndReceivingCircuit
title: Strip read in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, StripRead152.lean and its original source and build records.
statement: Defines strip read data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_strip_table_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (serveThenSettle89 context89)

open Seeker.Interface149 (Phase)

open Seeker.Identify150 (switched)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch home Complete)

open Seeker.StripTable152 (Cut Gates observed ports)

namespace Seeker.StripRead152

noncomputable def prepared (k : Fin 2) (n : Fin 4) := Prepare150.reached k n.val home

def rawAt (k : Fin 2) (s : Room) (q : Cut) : Room :=
  Trace150.cut k (Series150.stage k s q.1.val) (q.2.val+1)

def toCut (k : Fin 2) (n : Fin 4) (q : Cut) : LocalWord :=
  ((serveThenSettle89.append (Prepare150.knocks k n.val)).append
    (Series150.rounds k 0 q.1.val)).append (FusedTrace150.trace k q.1 (q.2.val+1))

end Seeker.StripRead152
