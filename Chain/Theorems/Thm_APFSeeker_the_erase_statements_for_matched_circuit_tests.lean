/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_erase_statements_for_matched_circuit_tests
title: Erase in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Erase151.lean and its original source and build records.
statement: The guard-forgetting interpretation preserves successful endpoints and exact address unions on this word family. Its converse fails on a concrete drawing.
-/
import Definitions.Def_APFSeeker_TheEraseForMatchedCircuitTests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Recognition150 (test SameWires)

open Seeker.Prepare150 (knocks reached)

open Seeker.Series150 (stage)

open Seeker.Split150 (feedback tick)

open Seeker.Trace150 (cut)

namespace Seeker.Erase151

theorem runBare (k : Fin 2) (s : Room) (i : Nat) :
    Executes step (bare k i) s (cut k s i) := by
  induction i with
  | zero => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | succ i ih => exact (executes_append step _ _ _ _).2 ⟨_,ih,_,⟨trivial,rfl⟩,rfl⟩

theorem runRounds (k : Fin 2) (s : Room) (r : Nat) :
    Executes step (rounds k r) s (stage k s r) := by
  induction r with
  | zero => rfl
  | succ r ih => exact (executes_append step _ _ _ _).2 ⟨_,ih,runBare k _ 5⟩

theorem cheapBare (k : Fin 2) (i : Nat) : charge (bare k i) ⊆ keys := by
  induction i with
  | zero => exact FusedTrace150.traceCost k 0 0
  | succ i ih =>
    change charge ((bare k i).append (.single (tick k))) ⊆ _
    rw [charge_append]
    change charge (bare k i) ∪ (keptFrag _ _ _ (tick k) ∪ ∅) ⊆ _
    simpa only [Split150.keptTick,Finset.union_empty] using ih

theorem cheapRounds (k : Fin 2) (r : Nat) : charge (rounds k r) ⊆ keys := by
  induction r with
  | zero => exact Finset.empty_subset _
  | succ r ih =>
    change charge ((rounds k r).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (cheapBare ..)

theorem cheapProbe (w : Identify150.Wiring) (k : Fin 2) (p : Interface149.Phase) (i : Nat) :
    charge (Recognition150.probe w k p i) ⊆ keys := by
  induction i with
  | zero => exact cheapBare k 0
  | succ i ih =>
    change charge ((Recognition150.probe w k p i).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (FusedTap150.cost ..)

theorem cheapChecks (w : Identify150.Wiring) (k : Fin 2) (r : Nat) :
    charge (Recognition150.checks w k r) ⊆ keys := by
  induction r with
  | zero => exact Finset.empty_subset _
  | succ r ih =>
    change charge ((Recognition150.checks w k r).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (cheapProbe ..)

/-- The guard-forgetting interpretation preserves successful endpoints and exact
address unions on this word family. Its converse fails on a concrete drawing. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let z := stage k (reached k n.val home) 4
      Complete C hr b (bypass k n) z ∧
      (∀ w, charge (test w k n) = charge (bypass k n) ∧
        ∀ t, Executes step (test w k n) (launch b) t → Executes step (bypass k n) (launch b) t) ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,test Identify150.earlierAlternative k n⟩ := by
  obtain ⟨orig,n,hp,h⟩ := Recognition150.named C hc hr b k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,_,paid,_,_,_,_⟩ := Domain089.namedFirst89 C hc hr b
  let z := stage k (reached k n.val home) 4
  have ok0 : SameWires Identify150.eightWiring := fun _ => Or.inl rfl
  obtain ⟨_,a,met,p0,bill,_⟩ := ((h _).2 ok0).1
  have total : charge (bypass k n) = keys := by
    simp only [bypass,charge_append,paid,Finset.union_eq_left.mpr (Prepare150.cost k n.val),
      Finset.union_eq_left.mpr (cheapRounds k 4)]
  have run : Executes step (bypass k n) (launch b) z :=
    (executes_append step _ _ _ _).2 ⟨_,(executes_append step _ _ _ _).2
      ⟨_,served,Prepare150.runs k _ _⟩,runRounds k _ 4⟩
  have capK := a.2
  change calibration gTwo (charge _) ≤ cap C gTwo at capK
  rw [p0] at capK
  have cost (w) : charge (test w k n) = keys := by
    simp only [test,charge_append,paid,Finset.union_eq_left.mpr (Prepare150.cost k n.val),
      Finset.union_eq_left.mpr (cheapChecks w k 4)]
  refine ⟨orig,n,⟨run,⟨⟨_,run⟩,?_⟩,met,total,?_,?_⟩,?_,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rwa [total]
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ run,total]
  · intro w
    refine ⟨(cost w).trans total.symm,?_⟩
    intro t rt
    have had : InClass C gTwo (launch b) ⟨gTwo,test w k n⟩ :=
      ⟨⟨t,rt⟩,by change calibration gTwo (charge _) ≤ _; rwa [cost]⟩
    have same := ((h w).2 ((h w).1.mp had)).1.1
    exact (Trial150.sameEnd rt same).symm ▸ run
  · intro wrong
    have bad := ((h _).1.mp wrong) 0
    exact (by decide : ¬ Identify150.agreesAtGate (Identify150.earlierAlternative 0)
      (Identify150.eightWiring 0)) bad

end Seeker.Erase151
