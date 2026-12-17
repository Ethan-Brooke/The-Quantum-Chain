/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_equal_arrival_times_on_the_driven_cycle_force_E4_among_binary_eights
title: Equal arrival times select E4 using only the four driven starts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 184 classification, the actual states of Sib row 1531 and the 49-state closure of the second binary drawing.
statement: The rival has only four input and state pairs reachable at rest from the driven cycle even with interrupted inputs. Equal times to reach the next state for the rising and falling input select E4 on that cycle alone.
-/
import Theorems.Thm_APFSeeker_the_only_least_binary_modulator_that_settles_after_every_held_knock_is_E4
import Theorems.Thm_APFSeeker_wider_crosses_allow_a_second_eight_even_with_one_change_and_four_held_states

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

/-- Even interrupted inputs cannot take the rival from its four states to a fifth fixed pair. -/
theorem driven (c : Fin 4) (cmds : List Bool) (a : Bool) :
    let z := cmds.foldl (fun y b => step Extra184.other b y) (Extra184.orbit c)
    step Extra184.other a z = z → ∃ d, a = inputAt d ∧ z = Extra184.orbit d := by
  let live : (Fin 8 → Bool) → Prop := fun y =>
    Nat.testBit 59367840382554438744866947843007647835773965894488602896378294875530645999923 (code y) = true
  have start : ∀ i, live (Extra184.orbit i) := by
    unfold live
    decide +kernel
  have close : ∀ y b, live y → live (step Extra184.other b y) := by
    unfold live
    decide +kernel
  have fixed : ∀ y b, live y → step Extra184.other b y = y →
      ∃ d, b = inputAt d ∧ y = Extra184.orbit d := by
    unfold live
    decide +kernel
  have kept : ∀ y, live y → live (cmds.foldl (fun v b => step Extra184.other b v) y) := by
    induction cmds with
    | nil => exact fun _ hy => hy
    | cons b cs ih => exact fun y hy => ih _ (close y b hy)
  exact fixed _ a (kept _ (start c))

/-- First arrival on the four ordinary knocks of E4. -/
theorem fourUpdates (c : Fin 4) (t : ℕ) :
    run e4Net (inputAt (c+1)) (Wide184.held c) t = Wide184.held (c+1) ↔ 4 ≤ t := by
  rw [← Wide184.sameRun]
  rcases Nat.lt_or_ge t 4 with ht | ht
  · interval_cases t <;> fin_cases c <;> decide +kernel
  · exact iff_of_true (Wide184.stable c t ht) ht

/-- At update three the rival has arrived exactly on the rising input. -/
theorem splitTimes (c : Fin 4) :
    run Extra184.other (inputAt (c+1)) (Extra184.orbit c) 3 = Extra184.orbit (c+1) ↔
      inputAt c = false := by
  fin_cases c <;> decide +kernel

theorem otherUpdates (c : Fin 4) (t : ℕ) :
    run Extra184.other (inputAt (c+1)) (Extra184.orbit c) t = Extra184.orbit (c+1) ↔
      (if inputAt c then 4 else 3) ≤ t := by
  rcases Nat.lt_or_ge t 4 with ht | ht
  · interval_cases t <;> fin_cases c <;> decide +kernel
  · have done : run Extra184.other (inputAt (c+1)) (Extra184.orbit c) t = Extra184.orbit (c+1) := by
      induction t, ht using Nat.le_induction with
      | base => fin_cases c <;> decide +kernel
      | succ k _ ih =>
        rw [run_succ', ih]
        fin_cases c <;> decide +kernel
    exact iff_of_true done (by split <;> omega)

/-- Equal arrival times on the two ordinary input directions suffice even
    when only the chosen four held pairs are in the domain. -/
theorem forced_on_cycle (w : Net 8) (hc : binary w) (s : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves w s) (b : ReadByTwo s p q) (r : QuarterTurns s p q)
    (f : HalfTurn w s)
    (same : ∀ t : ℕ, run w (inputAt 1) (s 0) t = s 1 ↔ run w (inputAt 2) (s 1) t = s 2) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net := by
  rcases classify checked w hc s p q a b r f with good | ⟨τ,e,he⟩
  · exact good
  · have test (c : Fin 4) :
        run Extra184.other (inputAt (c+1)) (Extra184.orbit c) 3 = Extra184.orbit (c+1) ↔
        run w (inputAt (c+1)) (s c) 3 = s (c+1) := by
      rw [← e, ← he c, ← he (c+1), run_relabel]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      funext i
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (τ i)
    have first := (test 0).mp ((splitTimes 0).mpr rfl)
    have second := (test 1).mpr ((same 3).mp first)
    have wrong := (splitTimes 1).mp second
    exact False.elim (Bool.noConfusion wrong)

end Seeker.Force184
