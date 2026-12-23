/-
name: APFVoid_with_the_reference_fixed_the_three_original_keys_leave_the_second_port_empty_and_the_writer_closed_and_a_second_packet_costs_at_least_four
title: With the reference fixed, the three original keys leave the second port empty and the writer closed, and a second packet costs at least four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. An executed preparation on the three keys that keeps the reference leaves the first port at 4, the second empty and the
    writer's guard shut after its six ticks.
 2. So one that puts anything at the second port, with the original service, costs at least four epsilon.
note: A lower bound; rows below raise it. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHomeReferenceKeptInEitherOfTwoSenses
import Theorems.Thm_APFVoid_on_the_three_original_keys_a_preparation_that_gives_the_home_reference_back_gives_the_whole_starting_field_back
import Theorems.Thm_APFVoid_with_the_second_packet_left_out_the_writers_guard_fails_and_with_the_reference_changed_both_signs_are_written_at_three_epsilon
import Definitions.Def_APFVoid_TheParityOfTheFourEntriesOfAJointAndTheCasesAFieldCanBeInBeforeTheWriter
import Definitions.Def_APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl

set_option autoImplicit false

namespace Astra.FixedTrials093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writer)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Lineage091 (atSix91)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.FixedReference093

theorem outcomes (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (fee : charge w ⊆ keys) (ref : retained m w y) :
    y.1.2 = seed ∧ y.1.2 site (port93 false) = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) ∧
    y.1.2 site (port93 true) = zeroJ ∧ writerAt 2 y.1.2 = zeroJ ∧
    Executes step Seeker.Coupling.motion y (atSix91 y) ∧
    (¬ runs (writer site) (atSix91 y)) ∧ ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have eq : y.1.2 = seed := ref.elim (intact m w fee go) (fixedSummand m w fee go)
  have z := (congrArg (writerAt 2) eq).trans immediate
  exact ⟨eq,(congrArg (fun F => F site (port93 false)) eq).trans initial.2,
    (congrArg (fun F => F site (port93 true)) eq).trans initial.1,z,FixedControls093.zeroStops z⟩

/-- A necessary cost for any proposed replacement, even if additional field
    material is allowed elsewhere and even before requiring a successful service. -/
theorem extraKey (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (ref : retained m w y) (arrived : y.1.2 site (port93 true) ≠ zeroJ) :
    4 ≤ (charge (w.append sameWord.val.2)).card ∧
    ∀ ε : NNReal, 4*ε ≤ Seeker.Price086.bill86 ε (w.append sameWord.val.2) := by
  have more : ¬ charge w ⊆ keys := fun sub => arrived (outcomes m w go sub ref).2.2.1
  have size : keys.card = 3 := by
    have h := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at h
    exact_mod_cast h
  have count : 4 ≤ (charge (w.append sameWord.val.2)).card := by
    change 4 ≤ (charge (w.append Seeker.Coupling.trial)).card
    rw [charge_append,Seeker.Coupling.cost.2.1]
    by_contra! small
    have eq : keys = charge w ∪ keys := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact more (Finset.Subset.trans Finset.subset_union_left eq.symm.subset)
  refine ⟨count,fun ε => ?_⟩
  change 4*ε ≤ ε*((charge (w.append sameWord.val.2)).card : NNReal)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end Astra.FixedTrials093
