/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_hidden_statements_for_matched_circuit_tests
title: Hidden in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Hidden151.lean and its original source and build records.
statement: A participation requirement would exhaust the gate set in any such presentation.
-/
import Definitions.Def_APFSeeker_TheHiddenForMatchedCircuitTests

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase input eight)

namespace Seeker.Hidden151

theorem visiblePack (v : Fin 8 → Bool) (x y z : Bool) : visible (pack v x y z) = v := by
  funext i
  exact dif_pos i.isLt

theorem visibleStep (a : Bool) (s : State) : visible (step a s) = eightStep a (visible s) :=
  visiblePack .. 

theorem visibleSchedule (w : List Bool) (s : State) :
    visible (drive step w s) = drive eightStep w (visible s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact (ih (step a s)).trans (congrArg (drive eightStep w) (visibleStep a s))

theorem pinsStay (a : Bool) (v : Fin 8 → Bool) :
    step a (pack v false true false) = pack (eightStep a v) false true false := by
  simp only [step, visiblePack]
  change pack _ (nor2 (v 0) true) true false = _
  cases v 0 <;> rfl

private theorem hiddenFixed : ∀ g x y z : Bool,
    nor2 g y = x → nor2 x z = y → nor2 y z = z →
    x = false ∧ y = true ∧ z = false := by decide +kernel

private theorem phaseUnique : ∀ p q : Phase, eight p = eight q → p = q := by decide +kernel

theorem allHeld (a : Bool) (s : State) : step a s = s ↔
    ∃! p : Phase, input p = a ∧ held p = s := by
  constructor
  · intro hs
    have fixed : eightStep a (visible s) = visible s := (visibleStep a s).symm.trans (congrArg visible hs)
    obtain ⟨p,ha,hv⟩ := (Interface149.eightAll a (visible s)).1 fixed
    obtain ⟨hx,hy,hz⟩ := hiddenFixed (s 0) (s 8) (s 9) (s 10)
      (congrFun hs 8) (congrFun hs 9) (congrFun hs 10)
    have eq : held p = s := by
      funext i
      fin_cases i <;> first
      | exact congrFun hv 0 | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3
      | exact congrFun hv 4 | exact congrFun hv 5 | exact congrFun hv 6 | exact congrFun hv 7
      | exact hx.symm | exact hy.symm | exact hz.symm
    refine ⟨p, ⟨ha,eq⟩, ?_⟩
    intro q hq
    apply phaseUnique
    exact (visiblePack ..).symm.trans ((congrArg visible hq.2).trans hv.symm)
  · rintro ⟨p,⟨rfl,rfl⟩,_⟩
    exact (pinsStay _ _).trans (congrArg (fun v => pack v false true false) (Interface149.eightHeld p))

theorem phaseRun : ∀ p : Phase,
    step (input p) (held p) = held p ∧
    settle step (!(input p)) 4 (held p) = held (p+1) := by decide +kernel

/-- Exactly one enabled coordinate before each of the four settling updates,
over the whole eleven-gate state. The next update fixes that state. -/
theorem oneChange : ∀ (p t : Fin 4),
    let a := !(input p)
    let s := settle step a t.val (held p)
    ∃! i : Fin 11, step a s i ≠ s i := by
  unfold ExistsUnique
  decide +kernel

theorem ports : ∀ p q : Phase,
    (((held p 3, held p 7) = (held q 3, held q 7)) ↔ p = q) ∧
    ((held (p+1) 3, held (p+1) 7) = (!(held p 7),held p 3)) := by decide +kernel

private theorem uniqueHigh : ∀ j : Fin 11, (∀ p : Phase, held p j = true) ↔ j = 9 := by decide +kernel

theorem unequalSupports : (support (step false (cleared 0))).card = 5 ∧
    (support (step false (cleared 2))).card = 6 := by decide +kernel

theorem noWiringTurn : ¬ History149.HasWiringTurn step := by
  rintro ⟨r,hinj,comm,two⟩
  have endAt : ∀ p : Phase, settle step (input p) 4
      (settle step (!(input p)) 4 (held p)) = held (p+2) := by decide +kernel
  have half (p : Phase) : held (p+2) = held p ∘ r :=
    (endAt p).symm.trans (two (input p) (held p) (phaseRun p).1)
  have r9 : r 9 = 9 := (uniqueHigh _).1 (fun p => (congrFun (half p) 9).symm.trans rfl)
  have clearHalf : cleared 2 = cleared 0 ∘ r := by
    funext i
    by_cases hi : i = 9
    · subst i
      simp [cleared,r9]
    · have hri : r i ≠ 9 := fun e => hi (hinj (e.trans r9.symm))
      simp only [cleared,Function.comp_apply,Function.update_of_ne hi,Function.update_of_ne hri]
      exact congrFun (half 0) i
  have covariance : step false (cleared 2) = step false (cleared 0) ∘ r := by
    rw [clearHalf, comm]
  have inc : (support (step false (cleared 2))).image r ⊆ support (step false (cleared 0)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrFun covariance i).symm.trans (Finset.mem_filter.mp hi).2⟩
  have bound := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ hinj,unequalSupports.1,unequalSupports.2] at bound
  omega

theorem nativeChanges :
    (∀ (p : Phase) (t : Fin 4), ∃ i : Fin 8, changes nativeAt p t i) ∧
    (∀ i : Fin 8, ∃ (p : Phase) (t : Fin 4), changes nativeAt p t i) := by decide +kernel

/-- The positions that ever change in these four legs consist exactly of the eight observed
coordinates. This does not assume a complete inventory for the other device or specify which
of its raw states are reachable by other preparations. -/
theorem activeExactly {ι : Type*} (path : Phase → Fin 5 → ι → Bool) (labels : Fin 8 ↪ ι)
    (same : ∀ p t i, path p t (labels i) = nativeAt p t i)
    (one : ∀ p t i j, changes path p t i → changes path p t j → i = j) (j : ι) :
    everChanges path j ↔ ∃ i, labels i = j := by
  have carry (p : Phase) (t : Fin 4) (i : Fin 8) (h : changes nativeAt p t i) :
      changes path p t (labels i) := by
    unfold changes at *
    simpa only [same] using h
  constructor
  · rintro ⟨p,t,hj⟩
    obtain ⟨i,hi⟩ := nativeChanges.1 p t
    exact ⟨i,one p t _ _ (carry p t i hi) hj⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨p,t,hi⟩ := nativeChanges.2 i
    exact ⟨p,t,carry p t i hi⟩

/-- A participation requirement would exhaust the gate set in any such presentation. -/
theorem completeIfParticipating {ι : Type*} (path : Phase → Fin 5 → ι → Bool) (labels : Fin 8 ↪ ι)
    (same : ∀ p t i, path p t (labels i) = nativeAt p t i)
    (one : ∀ p t i j, changes path p t i → changes path p t j → i = j)
    (participates : ∀ j, everChanges path j) : Function.Bijective labels :=
  ⟨labels.injective, fun j => (activeExactly path labels same one j).mp (participates j)⟩

end Seeker.Hidden151
