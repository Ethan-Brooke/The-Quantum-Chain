/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_ring_test_statements_for_source_and_receiving_circuit
title: Ring test in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RingTest152.lean and its original source and build records.
statement: Establishes ring test results for source and receiving circuit, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheRingTestForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires checks)

open Seeker.Trial150 (LocalWord)

open Seeker.Prepare150 (atPhase reached)

namespace Seeker.Rings152

private theorem correctChecks (w : Wiring) (k : Fin 2) (good : SameWires w) (r : Nat) :
    checks w k r = Series150.rounds k 0 r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [checks,Series150.rounds,ih,Recognition150.sameProbe w good]

theorem oneIff (w : Wiring) (k : Fin 2) (n : Fin 4) (s t : Room)
    (hp : atPhase k (reached k n.val s) 0) :
    Executes step (offer w k n) s t ↔ SameWires w ∧ t = finish k n s := by
  rw [offer, executes_append]
  constructor
  · rintro ⟨q,hq,run⟩
    obtain rfl : q = reached k n.val s := Trial150.sameEnd hq (Prepare150.runs k s _)
    exact ⟨Recognition150.acceptanceIdentifies w k _ _ hp run,
      (Recognition150.readRounds w k _ hp _ _ run).1⟩
  · rintro ⟨good,rfl⟩
    rw [correctChecks w k good]
    exact ⟨_,Prepare150.runs k s _,Series150.runs k _ 0 hp 4⟩

theorem cost (w : Wiring) (k : Fin 2) (n : Fin 4) :
    charge (offer w k n) ⊆ keys := by
  rw [offer,charge_append]
  exact Finset.union_subset (Prepare150.cost k n.val) (Erase151.cheapChecks w k 4)

private theorem prepGrid (k : Fin 2) (n : Nat) (s : Room) : (reached k n s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem grid (k : Fin 2) (n : Fin 4) (s : Room) : (finish k n s).1 = s.1 :=
  (Series150.grid ..).trans (prepGrid k n.val s)

theorem listed (k : Fin 2) (n : Fin 4) (s : Room) : (finish k n s).2.1 = s.2.1 :=
  (Series150.listed ..).trans (Prepare150.own k n.val s)

theorem keepsTask (C : NNReal) (hr : Respects C) (k : Fin 2) (n : Fin 4) (s : Room)
    (drawn : ∀ i, value (s.2.1 i) = true) (met : Return.satisfies C hr s) :
    Return.satisfies C hr (finish k n s) :=
  Series150.keepsTask C hr _ _ (grid ..) (fun i => by rw [listed]; exact drawn i) met

end Seeker.Rings152
