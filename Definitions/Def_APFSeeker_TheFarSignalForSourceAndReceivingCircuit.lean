/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheFarSignalForSourceAndReceivingCircuit
title: Far signal in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, FarSignal152.lean and its original source and build records.
statement: An executed two-site history, priced against the original launch including the preceding service, with both full carried families at its reached endpoint.
-/
import Theorems.Thm_APFSeeker_the_far_circuit_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_signal_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFMark.Inside (secondOf)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Trial152 (sourceEnd)

open Seeker.Signal152 (preword before phase target)

open Seeker.Circuit152 (load)

open Seeker.TwoHomes145 (remote extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.FarCircuit152 (travel)

open Seeker.Pair083 (named83)

namespace Seeker.FarSignal152

def deliver (n : Fin 4) (t : Bool) : LocalWord := ((preword n t).append travel).append (.single load)

noncomputable def room (n : Fin 4) (t : Bool) : Room := act load (remoteEnd (before n t))

def ask (n : Fin 4) (t : Bool) (i : Fin 8) := (deliver n t).append (target i)

/-- An executed two-site history, priced against the original launch including
the preceding service, with both full carried families at its reached endpoint. -/
def Receipt (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (z : Room) : Prop :=
  Executes step w (launch b) z ∧
  (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
  (∀ p, p = site ∨ p = remote → ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C z) = true) ∧
  charge w = insert extra keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
  ∀ {g : Ctx} (tail : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,w.append tail⟩ ↔
    (∃ y, Executes step tail z y) ∧ calibration gTwo (insert extra keys ∪ charge tail) ≤ cap C gTwo

end Seeker.FarSignal152
