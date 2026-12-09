/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_under_the_ruled_reading_the_wave_without_end_follows_from_the_forms_on_file_and_a_hinge_said_only_of_all_that_is_held
title: With the keeper putting a held state back as far as the perturbations can tell, the wave without end follows from the forms on file for B06 and a hinge said only of all that is held, which is strictly less than the hinge at each held state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-25, 19:39 Pacific time ("Yes"), as this seat's record
 RULING_the_keeper_puts_a_held_state_back_as_far_as_the_perturbations_can_tell_2026-11-25 has it; it is
 a named reading of the K layer and not an input. Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing.
 The theorem files of passes 188 and 189. The forms on file for sentences of B06, which are candidates
 and not declared forms: Def_APFPaper1_OneRecordEach and Def_APFPaper1_DrawingIsKeeping
 (EveryRecordIsDrawn). FOUNDATION_INPUTS is not consumed: no declared form is used. The files imported
 are headed at this revision or at earlier revisions of the inputs.
consumes_inputs: none.
named_hypotheses: the hinge HoldingOnAllThatIsHeldIsDrawing (NOT RULED, in no declared form); the clause of
 OneRecordEach for a given assignment of records, and that the record of the one distinction is not
 empty; EveryRecordIsDrawn; a protocol that draws no tested distinction; hfree for that protocol;
 PutsBackUpToUnseen for the keeper (the typing, this seat's, of the reading ruled today). Parts 2 and 3
 are of supplied worlds and have none.
statement: Part 1. (the_hinge_at_each_held_state_gives_the_hinge_on_all_that_is_held) where some state is
 held. (the_hinge_on_all_that_is_held_gives_the_hypothesis_of_pass_184) where drawing the distinction
 takes a record.
 (under_the_ruled_reading_the_wave_without_end_from_the_forms_on_file_and_the_hinge_on_all_that_is_held)
 under the named hypotheses, some perturbation of the class and some held state give a run without end
 of knocking over and bringing back, every state of it held, and its sides the oscillator.
 Part 2. (the_hinge_on_all_that_is_held_does_not_give_the_hinge_at_each_held_state) the world
 PartlyInReach with the source data of pass 188 meets the first and not the second.
 Part 3. (the_world_of_a_side_and_the_ring_with_source_data_meets_what_the_assembly_asks)
 (with_the_ring_in_the_state_the_assembly_runs) the world SideAndRing of pass 189, with that source
 data, meets every hypothesis of the theorem of Part 1, and the theorem is run in it.
reading: the ruling takes the place of the stronger of the two unruled sentences. What is left unruled on
 this way is the hinge said of all that is held, which is what B02's word "enforceable" says in the
 Supplement.
not_claimed: that the hinge is the author's reading; that the forms named are declared forms; that
 PutsBackUpToUnseen is the only typing of what was ruled; that a change the perturbations cannot see is a
 gauge change; that the worlds are worlds of the inputs; that the wave or any motion is derived from the
 declared forms; that the return is free; time as a primitive.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_from_the_forms_on_file_for_B06_and_one_hinge_and_what_holding_at_each_held_state_comes_to
import Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

/-! ## Part 1. The hinge said of all that is held, and the assembly -/

theorem the_hinge_at_each_held_state_gives_the_hinge_on_all_that_is_held
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hsome : ∃ x, held x)
    (hhinge : HoldingIsDrawing pert held reads after maintained sufficient usesToRealize) :
    HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize := by
  intro p d hm
  obtain ⟨x, hx⟩ := hsome
  exact hhinge p d x hx (fun t ht => hm t ht x hx)

theorem the_hinge_on_all_that_is_held_gives_the_hypothesis_of_pass_184
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hhinge : HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient
      usesToRealize)
    (d0 : D)
    (hpos : ∀ p, DrawsOne maintained sufficient usesToRealize p d0 → (maintained p).Nonempty) :
    ∀ p, MaintainsAgainst pert held (reads d0) (after p) → (maintained p).Nonempty :=
  fun p hm => hpos p (hhinge p d0 hm)

theorem under_the_ruled_reading_the_wave_without_end_from_the_forms_on_file_and_the_hinge_on_all_that_is_held
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop)
    (hhinge : HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient
      usesToRealize)
    (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x))
    (p : P) (hC : PutsBackUpToUnseen pert held (reads d0) after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held (reads d0) g ∧ e j = g x) ∧
        reads d0 (e j) = oscillator (reads d0 x) (2 * j) ∧
        reads d0 (t (e j)) = oscillator (reads d0 x) (2 * j + 1) :=
  put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end pert held
    (reads d0) after (fun q => (maintained q).Nonempty)
    (the_hinge_on_all_that_is_held_gives_the_hypothesis_of_pass_184 pert held reads after maintained
      sufficient usesToRealize hhinge d0
      (fun q hq =>
        a_distinction_with_a_record_of_its_own_is_drawn_only_by_a_protocol_that_keeps_a_record
          maintained sufficient usesToRealize recordOf hone d0 hne q hq))
    n
    (a_protocol_that_draws_no_tested_distinction_keeps_no_record maintained sufficient
      usesToRealize tested hevery n hnone)
    hfree p hC

/-! ## Part 2. The hinge said of all that is held is strictly less -/

theorem the_hinge_on_all_that_is_held_does_not_give_the_hinge_at_each_held_state :
    HoldingOnAllThatIsHeldIsDrawing PartlyInReach.pert (fun _ => True)
        (fun (_ : Unit) (z : PartlyInReach.St) => z.2) PartlyInReach.after
        SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize ∧
      ¬ HoldingIsDrawing PartlyInReach.pert (fun _ => True)
        (fun (_ : Unit) (z : PartlyInReach.St) => z.2) PartlyInReach.after
        SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize := by
  constructor
  · intro q d hm
    cases q with
    | true => exact ⟨∅, fun _ h => absurd h (Set.notMem_empty _), rfl, trivial⟩
    | false =>
      have h : (PartlyInReach.after false (fun z => (z.1, xor z.2 z.1)) (true, false)).2 = false :=
        hm (fun z => (z.1, xor z.2 z.1)) rfl (true, false) trivial
      have h' : (true : Bool) = false := h
      exact Bool.noConfusion h'
  · intro h
    have hold : HoldsAt PartlyInReach.pert (fun (_ : Unit) (z : PartlyInReach.St) => z.2)
        PartlyInReach.after false () (false, false) := by
      intro t ht
      have e : t = fun z => (z.1, xor z.2 z.1) := ht
      subst e
      rfl
    obtain ⟨_, _, hs, _⟩ := h false () (false, false) trivial hold
    exact Bool.noConfusion hs

/-! ## Part 3. The world of a side and the ring, with source data -/

theorem the_world_of_a_side_and_the_ring_with_source_data_meets_what_the_assembly_asks :
    HoldingOnAllThatIsHeldIsDrawing SideAndRing.pert SideAndRing.held
        (fun (_ : Unit) (z : SideAndRing.St) => z.1) SideAndRing.after
        SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize ∧
      (∀ (t : SideAndRing.St → SideAndRing.St) (z : SideAndRing.St),
        (SideAndRing.after false t z).1 = (t z).1) ∧
      PutsBackUpToUnseen SideAndRing.pert SideAndRing.held (fun z : SideAndRing.St => z.1)
        SideAndRing.after true := by
  obtain ⟨h1, _, h3⟩ := the_world_of_a_side_and_the_ring_meets_what_pass_184_asks
  refine ⟨?_, h3,
    with_the_ring_in_the_state_the_keeper_puts_back_up_to_a_change_the_perturbation_cannot_see⟩
  intro q d hm
  have hq : q = true := h1 q hm
  subst hq
  exact ⟨∅, fun _ h => absurd h (Set.notMem_empty _), rfl, trivial⟩

theorem with_the_ring_in_the_state_the_assembly_runs :
    ∃ t ∈ SideAndRing.pert, ∃ x, SideAndRing.held x ∧ ∃ e : Nat → SideAndRing.St, e 0 = x ∧
      ∀ j, SideAndRing.held (e j) ∧ e (j + 1) = SideAndRing.after true t (e j) ∧
        (e j).1 = oscillator x.1 (2 * j) ∧ (t (e j)).1 = oscillator x.1 (2 * j + 1) := by
  obtain ⟨_, recs, hne, hevery, hnone, _⟩ :=
    the_witness_world_of_pass_184_with_its_source_data_meets_the_forms_and_the_hinge
  obtain ⟨hh, hfree, hC⟩ :=
    the_world_of_a_side_and_the_ring_with_source_data_meets_what_the_assembly_asks
  obtain ⟨t, ht, x, hx, e, e0, he⟩ :=
    under_the_ruled_reading_the_wave_without_end_from_the_forms_on_file_and_the_hinge_on_all_that_is_held
      SideAndRing.pert SideAndRing.held (fun (_ : Unit) (z : SideAndRing.St) => z.1)
      SideAndRing.after SourceWitness.maintained SourceWitness.sufficient
      SourceWitness.usesToRealize (fun _ => True) hh (fun _ => Set.univ) recs () hne hevery false
      (fun d _ => hnone d) (fun t z => hfree t z) true hC
  exact ⟨t, ht, x, hx, e, e0, fun j => ⟨(he j).1, (he j).2.1, (he j).2.2.2.1, (he j).2.2.2.2⟩⟩

end APFPaper5.K1
