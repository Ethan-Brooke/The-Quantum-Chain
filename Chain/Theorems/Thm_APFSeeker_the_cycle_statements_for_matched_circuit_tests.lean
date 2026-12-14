/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_cycle_statements_for_matched_circuit_tests
title: Cycle in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Cycle151.lean and its original source and build records.
statement: On one continuous four-knock experiment, a gate outside the eight labelled ones has a single value throughout every cut, including the extra fixed-arrival check.
-/
import Theorems.Thm_APFSeeker_the_hidden_statements_for_matched_circuit_tests

set_option autoImplicit false

open Seeker.Interface149 (Phase)

open Seeker.Hidden151 (changes nativeAt)

namespace Seeker.Cycle151

/-- On one continuous four-knock experiment, a gate outside the eight labelled ones has
a single value throughout every cut, including the extra fixed-arrival check. -/
theorem hiddenConstant {ι : Type*} (path : Phase → Fin 6 → ι → Bool) (labels : Fin 8 ↪ ι)
    (same : ∀ p (t : Fin 5) i, path p t.castSucc (labels i) = nativeAt p t i)
    (one : ∀ p t i j, changes (fun q (s : Fin 5) => path q s.castSucc) p t i →
      changes (fun q (s : Fin 5) => path q s.castSucc) p t j → i = j)
    (next : ∀ p, path p 4 = path (p+1) 0) (fixed : ∀ p, path p 5 = path p 4)
    (j : ι) (outside : ¬ ∃ i, labels i = j) : ∀ p t, path p t j = path 0 0 j := by
  let first := fun p (s : Fin 5) => path p s.castSucc
  have unchanged : ¬ Hidden151.everChanges first j :=
    fun h => outside ((Hidden151.activeExactly first labels same one j).mp h)
  have atAdjacent (p : Phase) (t : Fin 4) :
      first p t.castSucc j = first p t.succ j := by
    by_contra moving
    exact unchanged ⟨p,t,moving⟩
  have atStart (p : Phase) (t : Fin 5) : first p t j = first p 0 j := by
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih => exact (atAdjacent p t).symm.trans ih
  have boundary (p : Phase) : path (p+1) 0 j = path p 0 j :=
    (congrFun (next p) j).symm.trans (atStart p 4)
  have phaseStart (p : Phase) : path p 0 j = path 0 0 j := by
    induction p using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq : i.succ = i.castSucc + 1 := by fin_cases i <;> rfl
      rw [eq]
      exact (boundary i.castSucc).trans ih
  intro p t
  apply Eq.trans _ (phaseStart p)
  refine Fin.lastCases ?_ (fun i => atStart p i) t
  exact (congrFun (fixed p) j).trans (atStart p 4)

end Seeker.Cycle151
