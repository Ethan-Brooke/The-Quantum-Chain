/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_trial_field_statements_for_signed_circuit_records
title: Trial field in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, TrialField140.lean and its original source and build records.
statement: A single prefix with identical original grid, record book and marks has the same price for every initial first-way link table. Later words have their actual execution guard.
-/
import Definitions.Def_APFSeeker_TheTrialFieldForSignedCircuitRecords

set_option autoImplicit false

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Incidence139 APFOne.TubesInSpace

namespace Seeker.TrialField140

private theorem oneAction {g h : Ctx} (f : Fr g h) (hf : skipsFirst f = true)
    (L : LinksQ) (x : StQ g) :
    actQO f (setFirst L x) = setFirst L (actQO f x) := by
  cases f with
  | grid _ a => cases a <;> first | rfl | contradiction
  | marks => rfl
  | knockBoth => rfl

private theorem oneGuard {g h : Ctx} (f : Fr g h) (L : LinksQ) (x : StQ g) :
    runsQO f (setFirst L x) ↔ runsQO f x := by
  cases f <;> rfl

theorem runSet {g h : Ctx} (w : Word Fr g h) (hw : noFirst w = true)
    (L : LinksQ) {x : StQ g} {z : StQ h} (run : Executes stepQO w x z) :
    Executes stepQO w (setFirst L x) (setFirst L z) := by
  induction w with
  | nil => cases run; rfl
  | cons f w ih =>
    obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨u, ⟨hg, rfl⟩, hu⟩ := run
    exact ⟨_, ⟨(oneGuard f L _).mpr hg, (oneAction f hf L _).symm⟩, ih ht hu⟩

theorem liftRun {g h : Ctx} (w : Word Fr g h) (hw : noFirst w = true)
    (L : LinksQ) {x : St g} {z : St h} (run : Executes step w x z) :
    Executes stepQO w (liftRoom L x) (liftRoom L z) :=
  runSet w hw L ((at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world
    w x _).mpr ⟨z, rfl, run⟩)

/-- The six-tick writer and keeper, the settling sweep and the selected mark intervention
    all leave the first way's transport table unqueried. -/
theorem wholeSkips (k : Fin 2) : noFirst (Knock132.wholeWord k) = true := by
  fin_cases k <;> rfl

private theorem uniqueEnd {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y z : StQ h}
    (a : Executes stepQO w x y) (b : Executes stepQO w x z) : y = z := by
  induction w with
  | nil => exact a.symm.trans b
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := a
    obtain ⟨_,⟨_,rfl⟩,b⟩ := b
    exact ih a b

/-- A single prefix with identical original grid, record book and marks has the same price
    for every initial first-way link table. Later words have their actual execution guard. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let z := Knock132.after k (afterService89 named83)
    let w := Knock132.wholeWord k
    HeldGrid138.OriginalRun C hr b k ∧
      ∀ L : LinksQ, Executes stepQO w (liftRoom L x) (liftRoom L z) ∧
        InClassQO C gTwo (liftRoom L x) ⟨gTwo,w⟩ ∧
        (∀ {h : Ctx} (v : Word Fr gTwo h),
          InClassQO C gTwo (liftRoom L x) ⟨h,w.append v⟩ ↔
           (∃ y, Executes stepQO v (liftRoom L z) y) ∧
           calibration gTwo (Dispatch.keys ∪ OccupiedFlight.charge v) ≤ cap C gTwo) := by
  intro x z w
  have service : HeldGrid138.OriginalRun C hr b k := Knock132.named C hc hr b k
  refine ⟨service, fun L => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,adm,_,_,keys,_,_⟩ := service
  have moved := liftRun w (wholeSkips k) L run
  refine ⟨moved, ⟨⟨_,moved⟩,adm.2⟩, ?_⟩
  intro h v
  -- The partial interpreter is deterministic and the paid union is the original word's.
  change _ ∧ _ ↔ _ ∧ _
  apply and_congr
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨m,hm,ht⟩ := (executes_append stepQO w v _ _).mp hy
      have eq : m = liftRoom L z := uniqueEnd w hm moved
      exact ⟨y,eq ▸ ht⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(executes_append stepQO w v _ _).mpr ⟨_,moved,hy⟩⟩
  · change calibration gTwo (OccupiedFlight.charge (w.append v)) ≤ _ ↔ _
    rw [OccupiedFlight.charge_append, keys]

end Seeker.TrialField140
