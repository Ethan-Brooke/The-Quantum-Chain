/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_lighting_one_sign_at_rest_suppresses_just_its_listeners
title: Lighting one sign at rest suppresses just its listeners on the next simultaneous update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's network step and the sign turn of Seeker 188 on the ordinary first state.
statement: At a fixed state, lighting one dark mark turns off each mark that reads it and
 leaves all others as they were. The next value of mark zero detects contact with mark seven.
-/
import Definitions.Def_APFSeeker_TheOrdinaryTransitionsAndAnInputOnlyTestOfTheDisturbedSign

set_option autoImplicit false

namespace Seeker.Source190

open APFSib.EightMarks (Net step cross valueOf)
open Seeker.Interface149 (eight)
open Seeker.Origin188 (op)

/-- The two runs have the same input. Only the source at j is lit in addition. -/
theorem light {n : ℕ} (w : Net n) (a : Bool) (x y : Fin n → Bool) (j : Fin n)
    (fixed : step w a x = x) (dark : x j = false) (flip : y j = !(x j))
    (same : ∀ k, k ≠ j → y k = x k) (i : Fin n) :
    step w a y i = if some j ∈ w i then false else x i := by
  by_cases hj : some j ∈ w i
  · rw [if_pos hj]
    apply decide_eq_false
    intro h
    have hy : y j = false := h (some j) hj
    simp [flip, dark] at hy
  rw [if_neg hj]
  have eq : ∀ s ∈ w i, valueOf a y s = valueOf a x s := by
    rintro (_ | k) hk
    · rfl
    · exact same k (fun h => hj (h ▸ hk))
  calc
    step w a y i = step w a x i := by
      apply Bool.eq_iff_iff.mpr
      simp only [step, cross, decide_eq_true_eq]
      exact forall_congr' fun s => forall_congr' fun hs => by rw [eq s hs]
    _ = x i := congrFun fixed i

theorem contact (w : Net 8) (h : ordinary w) :
    predict w [2,0] 0 = false ↔ some 7 ∈ w 0 := by
  have fixed : step w false (eight 0) = eight 0 := (h 0).1
  have same : ∀ k : Fin 8, k ≠ 7 → op 2 (eight 0) k = eight 0 k := by decide
  change step w false (op 2 (eight 0)) 0 = false ↔ _
  rw [light w false (eight 0) (op 2 (eight 0)) 7 fixed (by decide) (by decide) same 0]
  simp [show eight 0 0 = true by decide]

end Seeker.Source190
