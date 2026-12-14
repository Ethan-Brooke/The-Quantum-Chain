/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_recognition_statements_for_modulator_identification
title: Recognition in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Recognition150.lean and its original source and build records.
statement: One preparation length works for every proposed drawing. Whole-word admission is the acceptance criterion, and every accepted word retains the physical task and price.
-/
import Definitions.Def_APFSeeker_TheRecognitionForModulatorIdentification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Interface149 (Phase input eight)

open Seeker.Identify150 (Wiring update switched agreesAtGate eightWiring)

open Seeker.FusedTrace150 (offered)

open Seeker.Trace150 (cut expected)

open Seeker.Prepare150 (atPhase nextPhase)

open Seeker.Series150 (stage)

namespace Seeker.Recognition150

theorem readBack (w : Wiring) (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p)
    (n : Nat) (z : Room) (go : Executes step (probe w k p n) s z) :
    z = cut k s n ∧ ∀ i : Nat, i ≤ n → prediction w p i = expected p i := by
  induction n generalizing z with
  | zero =>
    have run : Executes step (probe w k p 0) s (cut k s 0) := ⟨_,⟨trivial,rfl⟩,rfl⟩
    refine ⟨Trial150.sameEnd go run,?_⟩
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rfl
  | succ n ih =>
    obtain ⟨q,first,last⟩ := (executes_append step _ _ _ _).1 go
    obtain ⟨rfl,prior⟩ := ih q first
    obtain ⟨which,hz⟩ := (FusedTrace150.vectorIff k s p hp n _ _).1 last
    refine ⟨hz,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · exact eq ▸ which
    · exact prior i (by omega)

theorem readRounds (w : Wiring) (k : Fin 2) (s : Room) (hp : atPhase k s 0)
    (r : Nat) (z : Room) (go : Executes step (checks w k r) s z) :
    z = stage k s r ∧ ∀ j : Nat, j < r → ∀ i : Fin 6,
      prediction w (nextPhase 0 j) i.val = expected (nextPhase 0 j) i.val := by
  induction r generalizing z with
  | zero =>
    exact ⟨go.symm, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨q,before,after⟩ := (executes_append step _ _ _ _).1 go
    obtain ⟨rfl,prior⟩ := ih q before
    obtain ⟨hz,matching⟩ := readBack w k (stage k s r) _ (Series150.phase k s 0 hp r) 5 _ after
    refine ⟨hz,?_⟩
    intro j hj i
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
    · subst j
      exact matching i.val (by omega)
    · exact prior j lt i

theorem acceptanceIdentifies (w : Wiring) (k : Fin 2) (s z : Room) (hp : atPhase k s 0)
    (go : Executes step (checks w k 4) s z) : SameWires w := by
  have h := (readRounds w k s hp 4 z go).2
  apply (Identify150.identifyFromOwnRuns w _).1
  intro p u
  have numbering : ∀ p : Phase, nextPhase 0 p.val = p := by decide +kernel
  simpa only [numbering,prediction,expected] using h p.val p.isLt u

theorem identicalPrediction (w : Wiring) (hw : SameWires w) : update w = eightStep := by
  funext a s
  rw [← Identify150.nativeEquation]
  funext i
  obtain direct|reversed := hw i
  · simp only [update,direct]
  · simp only [update,reversed,nor2,Bool.or_comm]

theorem sameProbe (w : Wiring) (hw : SameWires w) (k : Fin 2) (p : Phase) (i : Nat) :
    probe w k p i = FusedTrace150.trace k p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [probe,FusedTrace150.trace,ih,prediction,expected,identicalPrediction w hw]

theorem sameTest (w : Wiring) (hw : SameWires w) (k : Fin 2) (n : Fin 4) :
    test w k n = Series150.serial k n := by
  have same (r : Nat) : checks w k r = Series150.rounds k 0 r := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [checks,Series150.rounds,ih,sameProbe w hw]
  exact congrArg (fun a => (Domain089.serveThenSettle89.append (Prepare150.knocks k n.val)).append a) (same 4)

/-- One preparation length works for every proposed drawing. Whole-word admission
is the acceptance criterion, and every accepted word retains the physical task and price. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let s := Prepare150.reached k n.val home
      atPhase k s 0 ∧ ∀ w : Wiring,
      (InClass C gTwo (launch b) ⟨gTwo,test w k n⟩ ↔ SameWires w) ∧
      (SameWires w → Complete C hr b (test w k n) (stage k s 4) ∧ History149.HasWiringTurn (update w)) := by
  obtain ⟨orig,n,hp,complete,_⟩ := Series150.named C hc hr b k
  let s := Prepare150.reached k n.val home
  have prefixRun : Executes step (Domain089.serveThenSettle89.append (Prepare150.knocks k n.val))
      (launch b) s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,_⟩ := Domain089.namedFirst89 C hc hr b
    exact (executes_append step _ _ _ _).2 ⟨_,served,Prepare150.runs k _ _⟩
  refine ⟨orig,n,hp,?_⟩
  intro w
  constructor
  · constructor
    · rintro ⟨⟨z,go⟩,_⟩
      obtain ⟨q,hq,rest⟩ := (executes_append step _ _ _ _).1 go
      have eq := Trial150.sameEnd hq prefixRun
      subst q
      exact acceptanceIdentifies w k s z hp rest
    · intro hw
      rw [sameTest w hw]
      exact complete.2.1
  · intro hw
    rw [sameTest w hw, identicalPrediction w hw]
    exact ⟨complete,History149.eightWiring⟩

end Seeker.Recognition150
