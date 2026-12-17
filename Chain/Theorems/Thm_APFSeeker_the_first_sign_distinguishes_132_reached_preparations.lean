/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_first_sign_distinguishes_132_reached_preparations
title: Finite first-sign questions separate 132 preparations from one start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Direct reduction of the served ring operations from the designated held state and evaluation of the decoder.
statement: The decoder recovers each preparation index from its function of future first-sign answers. This separates the profiles without requiring all the alternative continuations to be run serially.
-/
import Definitions.Def_APFSeeker_ThePreparationAndSignTestsForTheServedRing
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Origin188

theorem recovered (i : Fin 132) : readBack (answer (prepAt i.val)) = i.val := by
  have check : ∀ q : Fin 11, ∀ r : Fin 12,
      readBack (answer (prepAt (12 * q.val + r.val))) = 12 * q.val + r.val := by
    intro q
    fin_cases q <;> decide +kernel
  have h := check ⟨i.val / 12, by omega⟩ ⟨i.val % 12, by omega⟩
  change readBack (answer (prepAt (12 * (i.val / 12) + i.val % 12))) =
    12 * (i.val / 12) + i.val % 12 at h
  rwa [Nat.div_add_mod] at h

theorem many : ∃ prep : Fin 132 → List (Fin 3),
    Function.Injective (fun i => answer (prep i)) := by
  refine ⟨fun i => prepAt i.val, ?_⟩
  intro i j he
  apply Fin.ext
  exact (recovered i).symm.trans ((congrArg readBack he).trans (recovered j))

end Seeker.Origin188
