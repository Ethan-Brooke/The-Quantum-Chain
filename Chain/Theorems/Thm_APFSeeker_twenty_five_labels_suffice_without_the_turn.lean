/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_twenty_five_labels_suffice_without_the_turn
title: Twenty-five labels suffice for all future input-only answers at both signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Direct comparison with the original low and high operations, followed by induction over input words.
statement: From the original start, a 25-valued code for the preparation predicts both signs after every input-only continuation. This gives an upper bound on that observation family alone.
-/
import Definitions.Def_APFSeeker_TheInputOnlyRingTable

set_option autoImplicit false

namespace Seeker.Origin188

namespace InputOnly

theorem start : bits 0 = Seeker.Interface149.eight 0 := by decide +kernel

theorem update : ∀ (i : Fin 59) (b : Bool),
    bits (nextState i b) = op (cmd b) (bits i) := by
  decide +kernel

theorem advanceTag : ∀ (i : Fin 59) (b : Bool),
    tag (nextState i b) = advance (tag i) b := by
  decide +kernel

theorem outputTag : ∀ i : Fin 59, showPair (tag i) = outputs (bits i) := by
  decide +kernel

theorem inputFold (i : Fin 59) (u : List Bool) :
    showPair (u.foldl advance (tag i)) = outputs (run (bits i) (u.map cmd)) := by
  induction u generalizing i with
  | nil => exact outputTag i
  | cons b u ih =>
    change showPair (u.foldl advance (advance (tag i) b)) =
      outputs (run (op (cmd b) (bits i)) (u.map cmd))
    rw [← advanceTag, ← update, ih]

theorem correct (u v : List Bool) : decode (code u) v = observation (u ++ v) := by
  unfold decode code observation
  rw [← List.foldl_append, inputFold, start]

end InputOnly

theorem small : ∃ code : List Bool → Fin 25, ∃ decode : Fin 25 → List Bool → Bool × Bool,
    ∀ u v, decode (code u) v = InputOnly.observation (u ++ v) :=
  ⟨InputOnly.code, InputOnly.decode, InputOnly.correct⟩

end Seeker.Origin188
