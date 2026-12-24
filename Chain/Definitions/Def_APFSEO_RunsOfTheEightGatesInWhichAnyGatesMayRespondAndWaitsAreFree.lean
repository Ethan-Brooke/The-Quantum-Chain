/-
name: APFSEO_RunsOfTheEightGatesInWhichAnyGatesMayRespondAndWaitsAreFree
title: Runs of the eight gates in which any gates may respond and waits are free
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Gates, LocalUpdate, Run, sole, (an instance). A run counts changes of the state only.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFPaper5_K1_on_Spencer_Browns_ring_the_knock_is_the_one_held_state_the_circuit_reaches_once_its_input_is_crossed_and_it_takes_four_steps_from_every_held_state

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

abbrev Gates := Fin 8 → Bool

/-- Any subset of gates can respond, using the values present before this update. -/
def LocalUpdate (a : Bool) (x y : Gates) : Prop :=
  ∀ i, y i = x i ∨ y i = eightStep a x i

/-- The counter counts changes of state. A delay costs no change. -/
inductive Run (a : Bool) (x : Gates) : ℕ → Gates → Prop
  | start : Run a x 0 x
  | delay {n y} : Run a x n y → Run a x n y
  | move {n y u} : Run a x n y → LocalUpdate a y u → u ≠ y → Run a x (n+1) u

def sole (a : Bool) (x : Gates) (i : Fin 8) : Prop :=
  ∀ j, (eightStep a x j ≠ x j ↔ j = i)

instance (a : Bool) (x : Gates) (i : Fin 8) : Decidable (sole a x i) := by
  unfold sole
  infer_instance

end OwnMotion
