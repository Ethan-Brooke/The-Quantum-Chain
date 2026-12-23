/-
name: APFVoid_with_the_reference_fixed_no_preparation_of_four_keys_with_the_service_puts_anything_at_the_second_port
title: With the reference fixed, no preparation of four keys with the service puts anything at the second port
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For every word whose whole bill with the original service is at most four keys: if the reference is kept, the field is
    the starting field, the second port is empty and the writer stays shut.
 2. So a second packet needs at least five. The same at four epsilon for every positive epsilon.
note: A bound only; the rows for five keys remove the limit on the price. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_APreparationWithTheOriginalServiceAfterIt
import Theorems.Thm_APFVoid_with_one_more_key_a_word_that_gives_the_home_reference_back_still_gives_the_whole_starting_field_back
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached
import Definitions.Def_APFVoid_TheCasesAFieldCanBeInWithOneMoreKey
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself

set_option autoImplicit false

namespace Astra.FourTrials093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (zeroJ)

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

open Astra.FixedTrials093 (retained)

private theorem cover (w : LocalWord) (small : (charge (whole w)).card ≤ 4) :
    ∃ e : Rec gTwo, charge w ⊆ insert e keys := by
  have eq : charge (whole w) = charge w ∪ keys := by
    change charge (w.append Seeker.Coupling.trial) = _
    rw [charge_append,Seeker.Coupling.cost.2.1]
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  have three : keys.card = 3 := by exact_mod_cast old
  have keep : keys ⊆ charge (whole w) := eq ▸ Finset.subset_union_right
  have n := Finset.card_sdiff_of_subset keep
  have one : (charge (whole w) \ keys).card ≤ 1 := by omega
  let _ : Nonempty (Rec gTwo) := ⟨inlE gTwo FourInvariant093.oldPair⟩
  obtain ⟨e,sub⟩ := Finset.card_le_one_iff_subset_singleton.mp one
  refine ⟨e,fun a ha => ?_⟩
  by_cases inside : a ∈ keys
  · exact Finset.mem_insert_of_mem inside
  · have full : a ∈ charge (whole w) := eq ▸ Finset.mem_union_left keys ha
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (sub (Finset.mem_sdiff.mpr ⟨full,inside⟩))))

private theorem seedAway : FourInvariant093.awayEven seed := by
  intro p q off
  by_cases pos : p=site ∧ q=port93 false
  · obtain ⟨rfl,rfl⟩ := pos
    rw [initial.2]; unfold corners; decide +kernel
  have neither : ¬(p=site ∧ (q=site ∨ q=port93 false)) := by tauto
  rw [noHiddenPacket p q neither]; unfold corners; decide +kernel

/-- The actual grid is restored for either meaning of fixed reference. -/
theorem intact (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (small : (charge (whole w)).card ≤ 4) (ref : retained m w y) : y.1.2 = seed := by
  obtain ⟨e,fee⟩ := cover w small
  rcases ref with actual | shadow
  · have classified := FourInvariant093.along w (start m) (start m) (A := seed)
      seedUniform seedHome seedAway fee (Or.inl ⟨rfl,0,rfl,rfl⟩)
    rw [Seeker.Pair083.reached83 w go] at classified
    exact (FourInvariant093.fixed seedHome actual classified).1
  · let R := Seeker.Coupling.source false
    have base : R site site = home := by decide +kernel
    have away : FourInvariant093.awayEven R := by
      intro p q off
      change corners 0 (TwoWaysGrid.onlyAtJ site site home p q)
      rw [TwoWaysGrid.onlyAtJ,if_neg off]; unfold corners; decide +kernel
    have u : uniform R := by
      intro p q
      by_cases atCell : p=site ∧ q=site
      · obtain ⟨rfl,rfl⟩ := atCell; rw [base]; exact ⟨1,by unfold corners; decide +kernel⟩
      · exact ⟨0,away p q atCell⟩
    have classified := FourInvariant093.along w (FirstPairRecord.start site false m)
      (start m) (A := seed) u base away fee (Or.inl ⟨rfl,0,rfl,rfl⟩)
    rw [Seeker.Pair083.reached83 w go] at classified
    exact (FourInvariant093.fixed base shadow classified).2

theorem outcomes (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (small : (charge (whole w)).card ≤ 4) (ref : retained m w y) :
    y.1.2 site (port93 false) = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) ∧ y.1.2 site (port93 true) = zeroJ ∧
    writerAt 2 y.1.2 = zeroJ ∧ Executes step Seeker.Coupling.motion y (atSix91 y) ∧
    (¬ runs (writer site) (atSix91 y)) ∧ ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have eq := intact m w go small ref
  have zero := (congrArg (writerAt 2) eq).trans immediate
  exact ⟨(congrArg (fun F => F site (port93 false)) eq).trans initial.2,
    (congrArg (fun F => F site (port93 true)) eq).trans initial.1,zero,FixedControls093.zeroStops zero⟩

theorem fifth (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (ref : retained m w y) (port : y.1.2 site (port93 true) ≠ zeroJ) :
    5 ≤ (charge (whole w)).card ∧ ∀ ε : NNReal, 5*ε ≤ Seeker.Price086.bill86 ε (whole w) := by
  have lower : 5 ≤ (charge (whole w)).card := by
    by_contra! few
    exact port (outcomes m w go (by omega) ref).2.1
  refine ⟨lower,fun ε => ?_⟩
  change 5*ε ≤ ε*((charge (whole w)).card : NNReal)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (by positivity)

/-- Exactly the user's tariff, with the physical positive price and the original service suffix. -/
theorem atFour (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (ref : retained m w y) (ε : NNReal) (positive : 0 < ε)
    (bill : Seeker.Price086.bill86 ε (whole w) = 4*ε) :
    y.1.2 site (port93 true) = zeroJ ∧ ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have eq : ((charge (whole w)).card : NNReal) = 4 := by
    change ε * ((charge (whole w)).card : NNReal) = 4*ε at bill
    rw [mul_comm ε] at bill
    exact mul_right_cancel₀ positive.ne' bill
  have small : (charge (whole w)).card = 4 := by exact_mod_cast eq
  have h := outcomes m w go small.le ref
  exact ⟨h.2.1,h.2.2.2.2.2⟩

end Astra.FourTrials093
