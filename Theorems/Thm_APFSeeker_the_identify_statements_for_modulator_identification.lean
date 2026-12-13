/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_identify_statements_for_modulator_identification
title: Identify in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Identify150.lean and its original source and build records.
statement: The identified update inherits both parts of Sib's E4 action.
-/
import Definitions.Def_APFSeeker_TheIdentifyForModulatorIdentification

set_option autoImplicit false

namespace Seeker.Identify150

open LawsOfForm

open Seeker.Interface149 (eight input)

theorem nativeEquation (a : Bool) (s : Gate → Bool) :
    update eightWiring a s = eightStep a s := by
  funext i
  fin_cases i <;> rfl

private theorem gateSeparation : ∀ (i : Gate) (a b : Source),
    (∀ (p : Fin 4) (t : Fin 5),
      nor2 (sourceValue (switched p) (reached p t) a)
           (sourceValue (switched p) (reached p t) b) =
      eightStep (switched p) (reached p t) i) →
    agreesAtGate (a,b) (eightWiring i) := by decide +kernel

theorem identifiable (w : Wiring) (seen : matchesTraces w) :
    ∀ i, agreesAtGate (w i) (eightWiring i) := by
  intro i
  apply gateSeparation i (w i).1 (w i).2
  intro p t
  exact congrFun (seen p t) i

theorem actionOnAllInputs (w : Wiring) (seen : matchesTraces w) :
    ∀ a s, update w a s = eightStep a s := by
  intro a s
  rw [← nativeEquation]
  funext i
  obtain direct | reversed := identifiable w seen i
  · simp only [update, direct]
  · simp only [update, reversed, nor2, Bool.or_comm]

/-- Full raw trace equality on each candidate's own run supplies every
one-update check. At time five this includes the repeat of the fixed
time-four state. All four runs start at the same labelled states as E4. -/
theorem identifyFromOwnRuns (w : Wiring)
    (trace : ∀ (p : Fin 4) (u : Fin 6),
      settle (update w) (switched p) u.val (eight p) =
        settle eightStep (switched p) u.val (eight p)) :
    (∀ i, agreesAtGate (w i) (eightWiring i)) ∧
      (∀ a s, update w a s = eightStep a s) := by
  have seen : matchesTraces w := by
    intro p t
    have previous := trace p t.castSucc
    have next := trace p t.succ
    change settle (update w) (switched p) t.val (eight p) = reached p t at previous
    change update w (switched p) (settle (update w) (switched p) t.val (eight p)) =
      eightStep (switched p) (reached p t) at next
    exact previous ▸ next
  exact ⟨identifiable w seen, actionOnAllInputs w seen⟩

/-- The identified update inherits both parts of Sib's E4 action. -/
theorem inheritsHalfTurn (w : Wiring) (seen : matchesTraces w) :
    let r := APFSib.TwoModulators.halfTurnRenaming
    (∀ a s, update w a (s ∘ r) = update w a s ∘ r) ∧
    (∀ a s, update w a s = s →
      settle (update w) a 4 (settle (update w) (!a) 4 s) = s ∘ r) := by
  have eq : update w = eightStep := funext fun a => funext fun s => actionOnAllInputs w seen a s
  rw [eq]
  exact ⟨APFSib.TwoModulators.the_half_turn_renaming_keeps_E4s_wiring,
    APFSib.TwoModulators.two_knocks_from_a_held_state_of_E4_reach_it_renamed⟩

theorem beforeHold : ∀ (p : Fin 4) (t : Fin 4),
    update earlierAlternative (switched p) (reached p t.castSucc) =
      eightStep (switched p) (reached p t.castSucc) := by decide +kernel

theorem heldCheckEssential : ¬ matchesTraces earlierAlternative := by
  intro seen
  have bad := identifiable earlierAlternative seen 0
  exact (by decide : ¬ agreesAtGate (earlierAlternative 0) (eightWiring 0)) bad

end Seeker.Identify150
