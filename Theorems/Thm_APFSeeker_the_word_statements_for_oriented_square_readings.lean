/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_word_statements_for_oriented_square_readings
title: Word in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Word143.lean and its original source and build records.
statement: Bind the two side offers separately to the identical original service, exact pickup, eleven clock ticks, native make/reread, and one clock-alignment tick.
-/
import Definitions.Def_APFSeeker_TheWordForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Word143

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flightRun served uniqueEnd)

open Seeker.PlanarTrial142 (pick inlet pickKey pickAddr)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

theorem inRun (L : LinksQ) (b : Bool) (k : Fin 2)
    (before : Executes stepQO (Knock132.wholeWord k) (liftRoom L (start site b named83)) (liftRoom L (served k))) :
    let x := liftRoom L (start site b named83)
    let s := liftRoom L (served k)
    Executes stepQO (throughPickup k) x (picked s) ∧ Executes stepQO (toCut k) x (cut s) := by
  intro x s
  have first : Executes stepQO (throughPickup k) x (picked s) := by
    apply (executes_append stepQO _ _ _ _).mpr
    refine ⟨inlet s,(executes_append stepQO _ _ _ _).mpr ⟨s,before,flightRun 6 s⟩,?_⟩
    exact ⟨_,⟨WorldTrial142.pickupRuns L k,rfl⟩,rfl⟩
  exact ⟨first,(executes_append stepQO _ _ _ _).mpr ⟨picked s,first,flightRun 11 _⟩⟩

theorem closeIff (x : StQ (context 11)) (side : Bool) (z : StQ gTwo) :
    Executes stepQO (close side) x z ↔ runsQO (make side) x ∧ z = closeState x side := by
  constructor
  · rintro ⟨_,⟨opened,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨opened,rfl⟩
  · rintro ⟨opened,rfl⟩
    have stored : runsQO (read side) (actQO (make side) x) := by
      change Function.update x.1.1.1 (key side) true (key side) = true
      exact Function.update_self ..
    exact ⟨_,⟨opened,rfl⟩,_,⟨stored,rfl⟩,_,⟨True.intro,rfl⟩,rfl⟩

theorem fullIff (k : Fin 2) (s x : StQ gTwo) (side : Bool)
    (arrives : Executes stepQO (toCut k) x (cut s)) (z : StQ gTwo) :
    Executes stepQO (full k side) x z ↔ test s side ∧ z = terminal s side := by
  rw [full,executes_append]
  constructor
  · rintro ⟨m,p,d⟩
    have e := uniqueEnd _ p arrives
    subst m
    exact (closeIff (cut s) side z).mp d
  · intro h
    exact ⟨cut s,arrives,(closeIff (cut s) side z).mpr h⟩

private theorem originalParts (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (service : HeldGrid138.OriginalRun C hr b k) :
    satisfies C hr (served k) ∧ charge (Knock132.wholeWord k) = keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := service
  exact ⟨task,spent⟩

private theorem keptFrom (C : NNReal) (hr : Respects C) (L : LinksQ) (s : St gTwo)
    (side : Bool) (ht : satisfies C hr s) :
    satisfies C hr ((terminal (liftRoom L s) side).1.1,(terminal (liftRoom L s) side).2) :=
  preservesTask C hr (liftRoom L s) side ht

private theorem earlyClass (C : NNReal) (p : Word Fr gTwo gTwo) (x z : StQ gTwo)
    (ran : Executes stepQO p x z) (kept : charge p = insert pickAddr keys) :
    InClassQO C gTwo x ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo := by
  change ((∃ t, Executes stepQO p x t) ∧ calibration gTwo (charge p) ≤ _) ↔ _
  rw [kept,PlanarTrial142.cost.1]
  exact and_iff_right ⟨z,ran⟩

private theorem pricing (C : NNReal) (w : Word Fr gTwo gTwo) (x y : StQ gTwo)
    (side : Bool) (a : Prop) (run : ∀ t, Executes stepQO w x t ↔ a ∧ t = y)
    (spent : charge w = paid side) :
    (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ a ∧ 5 ≤ cap C gTwo) ∧
    (a → ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
      (∃ t, Executes stepQO u y t) ∧ calibration gTwo (paid side ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = 5 * ε
    rw [spent,cost,mul_comm]
  · change ((∃ t, Executes stepQO w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [spent,cost]
    constructor
    · rintro ⟨⟨t,h⟩,budget⟩
      exact ⟨((run t).mp h).1,budget⟩
    · rintro ⟨h,budget⟩
      exact ⟨⟨y,(run y).mpr ⟨h,rfl⟩⟩,budget⟩
  · intro h t u
    simpa only [spent] using Trial142.suffix C w ((run y).mpr ⟨h,rfl⟩) u

/-- Bind the two side offers separately to the identical original service, exact
pickup, eleven clock ticks, native make/reread, and one clock-alignment tick. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) (side : Bool) :
    let x := liftRoom L (start site b named83)
    let s := liftRoom L (served k)
    let w := full k side
    let y := terminal s side
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x s ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (throughPickup k) x (picked s) ∧ charge (throughPickup k) = insert pickAddr keys ∧
    (InClassQO C gTwo x ⟨gTwo,throughPickup k⟩ ↔ 4 ≤ cap C gTwo) ∧
    Executes stepQO (toCut k) x (cut s) ∧ charge (toCut k) = insert pickAddr keys ∧
    (∀ z, Executes stepQO w x z ↔ test s side ∧ z = y) ∧
    charge w = paid side ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ test s side ∧ 5 ≤ cap C gTwo) ∧
    (test s side → satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 pickKey = true ∧
      y.1.1.1 (key side) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
        (∃ t, Executes stepQO u y t) ∧ calibration gTwo (paid side ∪ charge u) ≤ cap C gTwo) := by
  intro x s w y
  obtain ⟨service,allLinks⟩ := TrialField140.named C hc hr b k
  obtain ⟨before,adm,_⟩ := allLinks L
  obtain ⟨task,spent⟩ := originalParts C hr b k service
  obtain ⟨pickupRun,cutRun⟩ := inRun L b k before
  obtain ⟨pickSpent,cutSpent,wholeSpent⟩ := charges k side spent
  have run := fullIff k s x side cutRun
  have pickCap := earlyClass C (throughPickup k) x (picked s) pickupRun pickSpent
  obtain ⟨bill,capacity,future⟩ := pricing C w x y side (test s side) run wholeSpent
  have entire := keptFrom C hr L (served k) side task
  exact ⟨service,before,adm,pickupRun,pickSpent,pickCap,cutRun,cutSpent,run,wholeSpent,
    bill,capacity,fun a => ⟨entire,(recorded s side).1,(recorded s side).2,fun u => future a u⟩⟩

end Seeker.Word143
