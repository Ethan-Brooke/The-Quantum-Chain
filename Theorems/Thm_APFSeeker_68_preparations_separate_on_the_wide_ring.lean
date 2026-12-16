/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_68_preparations_separate_on_the_wide_ring
title: Finite first-sign questions separate 68 preparations from one start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The certified transition table for the wider drawing from the designated held state and the finite decoder.
statement: The decoder recovers each preparation index from its function of future first-sign answers. This separates the profiles without requiring all the alternative continuations to be run serially.
-/
import Definitions.Def_APFSeeker_TheFirstSignQuestionsForTheWideRing
import Theorems.Thm_APFSeeker_68_labels_predict_every_wide_first_sign

set_option autoImplicit false

namespace Seeker.Sign189

theorem recovered (i : Fin 68) : readBack (reply (prepAt i.val)) = i.val := by
  have read : ∀ j : Fin 68, readBack (WideTable.decode (WideTable.code (prepAt j.val))) = j.val := by
    decide +kernel
  have h : reply (prepAt i.val) = WideTable.decode (WideTable.code (prepAt i.val)) :=
    funext fun v => (WideTable.correct _ v).symm
  rw [h, read i]

theorem lower68 : ∃ prep : Fin 68 → List (Fin 3),
    Function.Injective (fun i => reply (prep i)) := by
  refine ⟨fun i => prepAt i.val, ?_⟩
  intro i j he
  apply Fin.ext
  exact (recovered i).symm.trans ((congrArg readBack he).trans (recovered j))

end Seeker.Sign189
