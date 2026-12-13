/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheControlForSourceAndReceivingCircuit
title: Control in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Control152.lean and its original source and build records.
statement: Defines control data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside

open Seeker.Dispatch (Room keys)

open Seeker.Circuit152 (state slot cell native pulse load)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Trial152 (sourceEnd loadedEnd scratch)

open Seeker.Identify150 (eightWiring)

open Seeker.Interface149 (Phase)

namespace Seeker.Control152

def resetGate : Fr gTwo gTwo := native (fun j => if j = slot 9 then .blank else cell j)

def ctrl : LocalWord := .cons resetGate (.single (pulse false))

def finish (s : Room) : Room := act (pulse false) (act resetGate s)

def leg (r : Nat) (mem : Form) : LocalWord :=
  .cons load ((Monitor152.schedule eightWiring mem r).append ctrl)

noncomputable def trial (n : Fin 4) (r : Nat) : LocalWord :=
  (Series150.serial 0 n).append (leg r scratch)

noncomputable abbrev endAt (n : Fin 4) (r : Nat) := finish (Monitor152.reached (loadedEnd n) r)

def countHigh (s : Room) := (Finset.univ.filter (fun i : Fin 11 => state s i = true)).card

end Seeker.Control152
