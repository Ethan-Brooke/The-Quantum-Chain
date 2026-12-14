/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_trace_statements_for_modulator_identification
title: Trace in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Trace150.lean and its original source and build records.
statement: An arbitrary offered eight-bit answer passes exactly at the actual vector. A failed positive test is an absent execution.
-/
import Definitions.Def_APFSeeker_TheTraceForModulatorIdentification

set_option autoImplicit false

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (Phase input eight)

open Seeker.Split150 (feedback tick)

open Seeker.Identify150 (switched)

open Seeker.Return (satisfies)

namespace Seeker.Trace150

theorem scanIff (k : Fin 2) (bits : Fin 8 → Bool) (scratch : Form)
    (s : Room) (hs : s.2.1 0 = scratch) (gates : List (Fin 8)) (z : Room) :
    Executes step (scan k bits scratch gates) s z ↔
      (∀ g ∈ gates, value (s.2.2 (Timed150.j k g)) = bits g) ∧ z = s := by
  induction gates with
  | nil => simp [scan, Executes, eq_comm]
  | cons g gs ih =>
    change Executes step ((Tap150.calibrated _ _ _).append _) s z ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨u,hg,tail⟩
      obtain ⟨ok,rfl⟩ := (Tap150.calibratedIff _ _ _ _ _ hs).mp hg
      obtain ⟨rest,eq⟩ := ih.mp tail
      exact ⟨List.forall_mem_cons.mpr ⟨ok,rest⟩,eq⟩
    · rintro ⟨all,eq⟩
      obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp all
      exact ⟨s,(Tap150.calibratedIff _ _ _ _ _ hs).mpr ⟨ok,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

theorem scanCost (k : Fin 2) (bits : Fin 8 → Bool) (scratch : Form) (gates : List (Fin 8)) :
    charge (scan k bits scratch gates) ⊆ keys := by
  induction gates with
  | nil => exact Finset.empty_subset _
  | cons g gs ih =>
    change charge ((Tap150.calibrated _ _ _).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset (Tap150.calibratedCost _ _ _) ih

theorem cutListed (k : Fin 2) (s : Room) (n : Nat) : (cut k s n).2.1 = s.2.1 := by
  have fb (x : Room) : (act (feedback k) x).2.1 = x.2.1 := by
    fin_cases k <;> funext i <;> fin_cases i <;> rfl
  have tx (x : Room) : (act (tick k) x).2.1 = x.2.1 := by
    fin_cases k <;> funext i <;> fin_cases i <;> rfl
  induction n with
  | zero => exact fb s
  | succ n ih => exact (tx _).trans ih

theorem cutGrid (k : Fin 2) (s : Room) (n : Nat) : (cut k s n).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem cutTask (C : NNReal) (hr : Respects C) (k : Fin 2) (s : Room) (n : Nat)
    (own : ∀ i : Fin 2, value (s.2.1 i) = true)
    (task : satisfies C hr s) : satisfies C hr (cut k s n) := by
  intro t ht
  have ok := task t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (cut k s n) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact (congrArg (APFPaper6.TiedGrid.readSide gTwo.1 (.inr (TicksBeforePair.site,false)))
      (cutGrid k s n)).trans ok
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    change APFMark.Inside.sideAt _ _ i (cut k s n).2 = true
    unfold APFMark.Inside.sideAt
    have paid := (congrArg value (congrFun (cutListed k s n) i)).trans (own i)
    simp only [paid, Bool.true_or]

theorem cutReading (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) :
    context89 (cut k s n).2 k = (switched p,expected p n) := by
  induction n with
  | zero =>
    change context89 (act (feedback k) s).2 k = _
    rw [Split150.feedbackReading,hp]
    rfl
  | succ n ih =>
    change context89 (act (tick k) (cut k s n)).2 k = _
    rw [Split150.tickReading,ih]
    rfl

theorem readsAtCut (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) (g : Fin 8) :
    value ((cut k s n).2.2 (Timed150.j k g)) = expected p n g := by
  rw [Timed150.rawGate, cutReading k s p hp n]

theorem scanAtCut (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) (gs : List (Fin 8)) (z : Room) :
    Executes step (scan k (expected p n) (s.2.1 0) gs) (cut k s n) z ↔ z = cut k s n := by
  have scratch : (cut k s n).2.1 0 = s.2.1 0 := congrFun (cutListed k s n) 0
  rw [scanIff k _ _ _ scratch]
  exact and_iff_right (fun g _ => readsAtCut k s p hp n g)

/-- An arbitrary offered eight-bit answer passes exactly at the actual vector.
A failed positive test is an absent execution. -/
theorem vectorIff (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) (bits : Fin 8 → Bool) (z : Room) :
    Executes step (scan k bits (s.2.1 0) gates) (cut k s n) z ↔
      bits = expected p n ∧ z = cut k s n := by
  have scratch : (cut k s n).2.1 0 = s.2.1 0 := congrFun (cutListed k s n) 0
  rw [scanIff k _ _ _ scratch]
  constructor
  · rintro ⟨answers,eq⟩
    refine ⟨funext (fun g => ?_),eq⟩
    exact (answers g (by simp [gates])).symm.trans (readsAtCut k s p hp n g)
  · rintro ⟨rfl,eq⟩
    exact ⟨fun g _ => readsAtCut k s p hp n g,eq⟩

theorem traceRuns (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) :
    Executes step (trace k p (s.2.1 0) n) s (cut k s n) := by
  induction n with
  | zero => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | succ n ih =>
    apply (executes_append step _ _ _ _).mpr
    refine ⟨_,ih,_,⟨trivial,rfl⟩,?_⟩
    exact (scanAtCut k s p hp (n+1) gates _).mpr rfl

theorem traceCost (k : Fin 2) (p : Phase) (scratch : Form) (n : Nat) :
    charge (trace k p scratch n) ⊆ keys := by
  induction n with
  | zero =>
    change keptFrag _ _ _ (feedback k) ∪ ∅ ⊆ _
    rw [Finset.union_empty,Split150.keptFeedback,← Knock132.nativeCharge]
    exact Knock132.nativeCost k
  | succ n ih =>
    change charge ((trace k p scratch n).append _) ⊆ _
    rw [charge_append]
    apply Finset.union_subset ih
    change keptFrag _ _ _ (tick k) ∪ charge (scan _ _ _ gates) ⊆ _
    rw [Split150.keptTick,Finset.empty_union]
    exact scanCost _ _ _ _

theorem five (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) :
    Executes step (trace k p (s.2.1 0) 5) s (cut k s 5) ∧
    charge (trace k p (s.2.1 0) 5) ⊆ keys ∧
    (cut k s 5).2.1 = s.2.1 ∧ (cut k s 5).1 = s.1 ∧
    ∀ (t : Fin 5) (g : Fin 8),
      value ((cut k s (t.val+1)).2.2 (Timed150.j k g)) =
        eightStep (switched p) (Identify150.reached p t) g :=
  ⟨traceRuns k s p hp _,traceCost _ _ _ _,cutListed _ _ _,cutGrid _ _ _,
    fun t g => readsAtCut k s p hp (t.val+1) g⟩

end Seeker.Trace150
