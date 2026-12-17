/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_132_labels_predict_every_first_sign
title: A code with 132 values predicts the first sign after every three-command suffix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Direct checking of the low and high operations and rotation on a closed set from the served start.
statement: A finite transition table reproduces the first sign for every finite command word. Hence a code of size 132 suffices for all such future answers. Only these three operations and this single readout are compared.
-/
import Definitions.Def_APFSeeker_TheThreeCommandRingTable
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Origin188

namespace ThreeCommands

theorem start : bits 0 = Seeker.Interface149.eight 0 := by decide +kernel

theorem update (b : Fin 3) : ∀ i : Fin 180,
    bits (nextState i b) = op b (bits i) := by
  fin_cases b <;> decide +kernel

theorem advanceTag (b : Fin 3) : ∀ i : Fin 180,
    tag (nextState i b) = advance (tag i) b := by
  fin_cases b <;> decide +kernel

theorem outputTag : ∀ i : Fin 180, firstSign (tag i) = bits i 3 := by
  decide +kernel

theorem inputFold (i : Fin 180) (u : List (Fin 3)) :
    firstSign (u.foldl advance (tag i)) = run (bits i) u 3 := by
  induction u generalizing i with
  | nil => exact outputTag i
  | cons b u ih =>
    change firstSign (u.foldl advance (advance (tag i) b)) =
      run (op b (bits i)) u 3
    rw [← advanceTag, ← update, ih]

theorem correct (u v : List (Fin 3)) : decode (code u) v = answer u v := by
  unfold decode code answer
  rw [← List.foldl_append, inputFold, start]
  unfold run
  rw [List.foldl_append]

end ThreeCommands

theorem upper132 : ∃ code : List (Fin 3) → Fin 132,
    ∃ decode : Fin 132 → List (Fin 3) → Bool, ∀ u v, decode (code u) v = answer u v :=
  ⟨ThreeCommands.code, ThreeCommands.decode, ThreeCommands.correct⟩

end Seeker.Origin188
