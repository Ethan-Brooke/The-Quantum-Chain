/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_monitor_statements_for_source_and_receiving_circuit
title: Monitor in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Monitor152.lean and its original source and build records.
statement: Establishes monitor results for source and receiving circuit, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheMonitorForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (switched Wiring)

open Seeker.Recognition150 (prediction)

open Seeker.Interface149 (Phase)

open Seeker.Trial150 (LocalWord)

open Seeker.Circuit152 (pulse state)

namespace Seeker.Monitor152

theorem fields (a : Bool) (s : Room) (n : Nat) :
    (flight a s n).1 = s.1 ∧ (flight a s n).2.1 = s.2.1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n h => exact ⟨(Circuit152.outer _ _).1.trans h.1,(Circuit152.outer _ _).2.trans h.2⟩

theorem steps (a : Bool) (s : Room) (n : Nat) :
    state (flight a s n) = settle Hidden151.step a n (state s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Circuit152.physicalUpdate a _).trans (congrArg (Hidden151.step a) ih)

theorem target (p : Phase) (s : Room) (h : state s = Hidden151.held p) (n : Nat) :
    Hidden151.visible (state (flight (switched p) s n)) = Trace150.expected p n := by
  induction n with
  | zero => exact (congrArg Hidden151.visible h).trans (Hidden151.visiblePack ..)
  | succ n ih =>
    exact (congrArg Hidden151.visible (Circuit152.physicalUpdate _ _)).trans
      ((Hidden151.visibleStep _ _).trans (congrArg (eightStep _) ih))

theorem guardCost (w : Wiring) (p : Phase) (scratch : Form) (n : Nat) :
    charge (guards w p scratch n) ⊆ keys := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    change charge ((guards w p scratch n).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (Finset.union_subset (Circuit152.cheap _) (Trace150.scanCost ..))

theorem runsIff (w : Wiring) (p : Phase) (s : Room) (h : state s = Hidden151.held p)
    (scratch : Form) (hs : s.2.1 0 = scratch) (n : Nat) (z : Room) :
    Executes step (guards w p scratch n) s z ↔
      z = flight (switched p) s n ∧ ∀ t ≤ n, prediction w p t = Trace150.expected p t := by
  induction n generalizing z with
  | zero =>
    change (s = z) ↔ _
    refine ⟨fun e => ⟨e.symm,fun t ht => ?_⟩,fun e => e.1.symm⟩
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rfl
  | succ n ih =>
    let v := flight (switched p) s (n+1)
    have hs' : v.2.1 0 = scratch := (congrFun (fields _ s (n+1)).2 0).trans hs
    have cell (i : Fin 8) : value (v.2.2 (Timed150.j 1 i)) = Trace150.expected p (n+1) i := by
      rw [← Circuit152.visibleSlot i]
      exact congrFun (target p s h (n+1)) i
    have scans (z' : Room) : Executes step
        (Trace150.scan 1 (prediction w p (n+1)) scratch Trace150.gates) v z' ↔
        prediction w p (n+1) = Trace150.expected p (n+1) ∧ z' = v := by
      rw [Trace150.scanIff _ _ _ v hs']
      constructor
      · rintro ⟨ok,eq⟩
        exact ⟨funext (fun i => (ok i (by simp [Trace150.gates])).symm.trans (cell i)),eq⟩
      · rintro ⟨ok,eq⟩
        exact ⟨fun i _ => (cell i).trans (congrFun ok i).symm,eq⟩
    change Executes step ((guards w p scratch n).append _) s z ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨u,first,v',⟨_,eq⟩,last⟩
      obtain ⟨rfl,earlier⟩ := (ih u).mp first
      change v' = v at eq
      subst v'
      obtain ⟨now,finish⟩ := (scans z).mp last
      exact ⟨finish,fun t ht => if eq : t = n+1 then eq ▸ now else earlier t (by omega)⟩
    · rintro ⟨rfl,all⟩
      exact ⟨_,(ih _).mpr ⟨rfl,fun t ht => all t (by omega)⟩,
        v,⟨trivial,rfl⟩,(scans _).mpr ⟨all _ le_rfl,rfl⟩⟩

theorem endFields (s : Room) (r : Nat) : (reached s r).1 = s.1 ∧ (reached s r).2.1 = s.2.1 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih => exact ⟨(fields ..).1.trans ih.1,(fields ..).2.trans ih.2⟩

theorem atRound (s : Room) (h : state s = Hidden151.held 0) (r : Nat) :
    state (reached s r) = Hidden151.held (Prepare150.nextPhase 0 r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    change state (flight _ _ 5) = _
    rw [steps,ih]
    have five : ∀ p : Phase, settle Hidden151.step (switched p) 5 (Hidden151.held p) =
        Hidden151.held (p+1) := by decide +kernel
    exact five _

theorem scheduleCost (w : Wiring) (scratch : Form) (r : Nat) :
    charge (schedule w scratch r) ⊆ keys := by
  induction r with
  | zero => exact Finset.empty_subset _
  | succ r ih =>
    change charge ((schedule w scratch r).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (guardCost ..)

theorem pathIff (w : Wiring) (scratch : Form) (s : Room)
    (hs : s.2.1 0 = scratch) (h : state s = Hidden151.held 0) (r : Nat) (z : Room) :
    Executes step (schedule w scratch r) s z ↔ z = reached s r ∧
      ∀ j < r, ∀ t ≤ 5, let p := Prepare150.nextPhase 0 j
        prediction w p t = Trace150.expected p t := by
  induction r generalizing z with
  | zero => exact ⟨fun e => ⟨e.symm,by omega⟩,fun e => e.1.symm⟩
  | succ r ih =>
    change Executes step ((schedule w scratch r).append _) s z ↔ _
    rw [executes_append]
    have last := runsIff w _ (reached s r) (atRound s h r) scratch
      ((congrFun (endFields s r).2 0).trans hs) 5
    constructor
    · rintro ⟨u,first,second⟩
      obtain ⟨rfl,early⟩ := (ih u).mp first
      obtain ⟨endAt,lastFits⟩ := (last z).mp second
      exact ⟨endAt,fun j hj => if eq : j = r then eq ▸ lastFits else early j (by omega)⟩
    · rintro ⟨rfl,all⟩
      exact ⟨_,(ih _).mpr ⟨rfl,fun j hj => all j (by omega)⟩,
        (last _).mpr ⟨rfl,all r (by omega)⟩⟩

theorem four (w : Wiring) (scratch : Form) (s : Room)
    (hs : s.2.1 0 = scratch) (h : state s = Hidden151.held 0) (z : Room) :
    Executes step (schedule w scratch 4) s z ↔ z = reached s 4 ∧ Recognition150.SameWires w := by
  rw [pathIff w scratch s hs h]
  have phase : ∀ p : Phase, Prepare150.nextPhase 0 p.val = p := by decide +kernel
  constructor
  · rintro ⟨eq,all⟩
    refine ⟨eq,(Identify150.identifyFromOwnRuns w (fun p t => ?_)).1⟩
    simpa only [phase,prediction,Trace150.expected] using all p.val p.isLt t.val (by omega)
  · rintro ⟨eq,fit⟩
    refine ⟨eq,fun j _ t _ => ?_⟩
    dsimp only [prediction,Trace150.expected]
    rw [Recognition150.identicalPrediction w fit]

end Seeker.Monitor152
