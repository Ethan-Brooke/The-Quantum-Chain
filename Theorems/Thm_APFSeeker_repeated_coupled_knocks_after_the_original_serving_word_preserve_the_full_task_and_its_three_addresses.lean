/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_repeated_coupled_knocks_after_the_original_serving_word_preserve_the_full_task_and_its_three_addresses
title: The original service followed by any finite number of coupled knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word execution and cost. The original two-cell keeper and Sib's original re-entry proof, atom pass 5.
status: Scoped original-world result.
statement: From either named preparation the original writer and keeper execute, both cells are drawn, the full carried task persists and the whole history has the same three addresses. A future suffix must execute from the reached finish and fit after the spent keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_repeated_original_coupled_knocks_execute_and_use_only_existing_keys
import Theorems.Thm_APFSeeker_the_two_drawn_cells_at_the_held_finish_preserve_every_carried_reading_under_repeated_knocks
import Theorems.Thm_APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Return (cls satisfies)

namespace Seeker.ServedKnocks370

/-- Start at either original named preparation. The existing pair write reaches the named
carrier. The original protocol serves, then an arbitrary finite number of native coupled
knocks execute on that very finish. Prices include the whole original history. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) (k : ℕ) :
    let x := FirstPairRecord.start site side named83
    let y := flatFinish named83
    let z := (act knock)^[k] y
    let w := sameWord.val.2.append (Knock370.word k)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Coupling.motion x (flatCut side named83) ∧
    step gTwo gTwo (writer site) (flatCut side named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) y ∧
    Executes step sameWord.val.2 x y ∧ InClass C gTwo x sameWord.val ∧ satisfies C hr y ∧
    (∀ i, LawsOfForm.value (y.2.1 i) = true) ∧
    Executes step (Knock370.word k) y z ∧ Executes step w x z ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    (∀ d ∈ heldTwo site, d.val z = d.val y) ∧
    charge sameWord.val.2 = keys ∧ charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,w.append u⟩ ↔
      (∃ s, Executes step u z s) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨owner, member, _, originalAdmission, originalRun, motion, _, write, _, carrier, keep, full, _⟩ :=
    Domain089.namedFirst89 C hc hr side
  have tail : Executes step (Knock370.word k) y z := Knock370.run k y
  have whole : Executes step w x z :=
    (executes_append step _ _ _ _).mpr ⟨y,originalRun,tail⟩
  have originalPrice : charge sameWord.val.2 = keys := Coupling.cost.2.1
  have price : charge w = keys := by
    change charge (Coupling.trial.append (Knock370.word k)) = _
    rw [charge_append, Coupling.cost.2.1, Finset.union_eq_left.mpr (Knock370.keys k)]
  have admitted : InClass C gTwo x ⟨gTwo,w⟩ := by
    refine ⟨⟨z,whole⟩,?_⟩
    change calibration gTwo (charge w) ≤ cap C gTwo
    rw [price, ← originalPrice]
    exact originalAdmission.2
  refine ⟨owner,member,motion,write,carrier,keep,originalRun,originalAdmission,full,Drawn370.drawn named83,
    tail,whole,admitted,Drawn370.task C hr named83 k full,Drawn370.readings named83 k,
    originalPrice,price,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [price, ← originalPrice, show calibration gTwo (charge sameWord.val.2) = 3 from Coupling.cost.2.2,
      mul_comm]
  · intro h u
    exact Ring109.suffixAfterThreeKeys C w whole price u

end Seeker.ServedKnocks370
