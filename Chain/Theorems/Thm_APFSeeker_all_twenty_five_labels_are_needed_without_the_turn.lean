/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_all_twenty_five_labels_are_needed_without_the_turn
title: Twenty-five different input-only profiles are reached on the served ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The first and second signs after the input-only preparations and their finite alternative suffixes.
statement: The 25-label bound is sharp. Every code predicting both signs for all input-only continuations must be injective on these witnesses.
-/
import Definitions.Def_APFSeeker_TheTwentyFiveInputOnlyWitnesses
import Theorems.Thm_APFSeeker_twenty_five_labels_suffice_without_the_turn

set_option autoImplicit false

namespace Seeker.Origin188.InputOnly

theorem recover : ∀ i : Fin 25, identify (fun v => observation (witness i ++ v)) = i.val := by
  decide +kernel

theorem distinct :
    Function.Injective (fun i : Fin 25 => fun v : List Bool => observation (witness i ++ v)) := by
  intro i j h
  exact Fin.ext ((recover i).symm.trans ((congrArg identify h).trans (recover j)))

theorem needed {X : Type} (encode : List Bool → X)
    (predict : X → List Bool → Bool × Bool)
    (ok : ∀ u v, predict (encode u) v = observation (u ++ v)) :
    Function.Injective (fun i => encode (witness i)) := by
  intro i j h
  apply distinct
  funext v
  exact (ok (witness i) v).symm.trans
    ((congrArg (fun x => predict x v) h).trans (ok (witness j) v))

theorem exactSize :
    ∃ encode : List Bool → Fin 25, ∃ predict : Fin 25 → List Bool → Bool × Bool,
      (∀ u v, predict (encode u) v = observation (u ++ v)) ∧
      Function.Injective (fun i => encode (witness i)) :=
  ⟨code, decode, correct, needed code decode correct⟩

end Seeker.Origin188.InputOnly
