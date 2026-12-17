/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_68_labels_predict_every_wide_first_sign
title: A code with 68 values predicts the first sign after every three-command suffix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Direct checking of the low and high operations and rotation on a closed set from the specified held start.
statement: A finite transition table reproduces the first sign for every finite command word. Hence a code of size 68 suffices for all such future replies. Only these three operations and this single readout are compared.
-/
import Definitions.Def_APFSeeker_TheThreeCommandWideTable
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Sign189

namespace WideTable

theorem start : bits 0 = Seeker.Interface149.eight 0 := by decide +kernel

theorem update (b : Fin 3) : ∀ i : Fin 144,
    bits (nextState i b) = alt b (bits i) := by
  fin_cases b <;> decide +kernel

theorem advanceTag (b : Fin 3) : ∀ i : Fin 144,
    tag (nextState i b) = advance (tag i) b := by
  fin_cases b <;> decide +kernel

theorem outputTag : ∀ i : Fin 144, firstSign (tag i) = bits i 3 := by
  decide +kernel

theorem inputFold (i : Fin 144) (u : List (Fin 3)) :
    firstSign (u.foldl advance (tag i)) = travel (bits i) u 3 := by
  induction u generalizing i with
  | nil => exact outputTag i
  | cons b u ih =>
    change firstSign (u.foldl advance (advance (tag i) b)) =
      travel (alt b (bits i)) u 3
    rw [← advanceTag, ← update, ih]

theorem correct (u v : List (Fin 3)) : decode (code u) v = reply u v := by
  unfold decode code reply
  rw [← List.foldl_append, inputFold, start]
  unfold travel
  rw [List.foldl_append]

end WideTable

theorem upper68 : ∃ code : List (Fin 3) → Fin 68,
    ∃ decode : Fin 68 → List (Fin 3) → Bool, ∀ u v, decode (code u) v = reply u v :=
  ⟨WideTable.code, WideTable.decode, WideTable.correct⟩

end Seeker.Sign189
