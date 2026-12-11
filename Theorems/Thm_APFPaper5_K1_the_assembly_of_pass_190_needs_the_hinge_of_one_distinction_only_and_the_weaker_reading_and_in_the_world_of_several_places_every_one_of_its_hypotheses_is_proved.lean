/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper5_K1_the_assembly_of_pass_190_needs_the_hinge_of_one_distinction_only_and_the_weaker_reading_and_in_the_world_of_several_places_every_one_of_its_hypotheses_is_proved
title: The assembly of pass 190 (the wave without end from the forms on file for B06, a hinge and a reading of how a held state is put back) restated with the hinge said of one distinction only and with the weaker reading of pass 198; and in the world of several places every one of its hypotheses is proved, at every interface and every carried place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"). A direction. No ruling.
 CONSULTED FIRST. Thm_APFPaper5_K1_under_the_ruled_reading_the_wave_without_end_follows_from_the_forms_
 on_file_and_a_hinge_said_only_of_all_that_is_held (pass 190): the assembly restated here, whose proof
 this one follows step for step. Thm_APFPaper5_K1_the_wave_without_end_from_the_forms_on_file_for_B06_
 and_one_hinge_... (pass 188) for its two lemmas on records. Thm_APFPaper5_K1_the_wave_without_end_
 needs_only_... (pass 198) for the weaker reading. Thm_APFMark_in_the_world_of_several_places_to_hold_
 a_side_against_the_crossing_... (pass 198) and Thm_APFMark_the_world_of_several_places_meets_the_
 proposed_form_of_the_reduced_B06_... (pass 197) for the world.
status: PART 1 is PROVED ON NAMED HYPOTHESES, with no world: the hinge of one distinction, one record
 each, every record drawn, a protocol that draws nothing and changes no side, and the weaker typing of
 the author's reading of 2026-11-25. The hinge is a hypothesis there and is not derived. PART 2 is said
 of SUPPLIED data: the world of pass 197 with the crossings supplied as the perturbations. In that world
 each hypothesis of Part 1 is proved. Nothing here follows from the declared forms.
statement: PART 1. The wave without end from the hinge of one distinction, the forms on file for B06 and
 the weaker reading; the same from the hinge on all that is held. PART 2. In the world of several
 places: a distinction is drawn exactly when the record of its place is kept; the protocol that keeps
 nothing draws nothing; to hold the side of a carried place on all that is held is to draw it; and the
 assembly runs with every hypothesis proved.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one
import Theorems.Thm_APFPaper5_K1_under_the_ruled_reading_the_wave_without_end_follows_from_the_forms_on_file_and_a_hinge_said_only_of_all_that_is_held
import Theorems.Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_is_to_keep_its_record_the_wave_runs_without_end_at_one_bill_and_a_hop_moves_a_mark_from_one_place_to_another
import Theorems.Thm_APFMark_the_world_of_several_places_meets_the_proposed_form_of_the_reduced_B06_every_part_is_drawn_alone_and_with_two_places_a_mark_can_be_taken_away_at_one_and_left_at_the_other

set_option autoImplicit false

namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

/-! ## Part 1. The assembly, with the hinge of one distinction and the weaker reading -/

/-- The wave without end, from: the hinge said of one distinction; each distinction recorded one way;
every record kept being the record of something drawn; a protocol that draws nothing and changes no
side; and a protocol that puts a held state back as far as runs of perturbations can tell. -/
theorem the_wave_without_end_from_the_hinge_of_one_distinction_the_forms_on_file_and_the_weaker_reading
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop) (d0 : D)
    (hhinge0 : ∀ p, MaintainsAgainst pert held (reads d0) (after p) →
      DrawsOne maintained sufficient usesToRealize p d0)
    (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x))
    (p : P) (hR : PutsBackAsFarAsRunsCanTell pert held (reads d0) after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧ ToldApartByNoRun pert (reads d0) (e j) x ∧
        reads d0 (e j) = oscillator (reads d0 x) (2 * j) ∧
        reads d0 (t (e j)) = oscillator (reads d0 x) (2 * j + 1) :=
  put_back_as_far_as_runs_can_tell_gives_the_wave_without_end pert held (reads d0) after
    (fun q => (maintained q).Nonempty)
    (fun q hm =>
      a_distinction_with_a_record_of_its_own_is_drawn_only_by_a_protocol_that_keeps_a_record
        maintained sufficient usesToRealize recordOf hone d0 hne q (hhinge0 q hm))
    n
    (a_protocol_that_draws_no_tested_distinction_keeps_no_record maintained sufficient
      usesToRealize tested hevery n hnone)
    hfree p hR

/-- The same from the hinge on all that is held, as pass 190 has it, with the weaker reading in place
of the stronger. -/
theorem the_wave_without_end_from_the_hinge_on_all_that_is_held_the_forms_on_file_and_the_weaker_reading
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
    (p : P) (hR : PutsBackAsFarAsRunsCanTell pert held (reads d0) after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧ ToldApartByNoRun pert (reads d0) (e j) x ∧
        reads d0 (e j) = oscillator (reads d0 x) (2 * j) ∧
        reads d0 (t (e j)) = oscillator (reads d0 x) (2 * j + 1) :=
  the_wave_without_end_from_the_hinge_of_one_distinction_the_forms_on_file_and_the_weaker_reading
    pert held reads after maintained sufficient usesToRealize tested d0
    (fun q hm => hhinge q d0 hm) recordOf hone hne hevery n hnone hfree p hR

end APFPaper5.K1

namespace APFMark.Places
open LawsOfForm APFPaper1.Enforce

/-! ## Part 2. In the world of several places every hypothesis is proved -/

/-- In the world of several places a distinction is drawn exactly when the record of its place is
kept. -/
theorem in_the_world_of_several_places_a_distinction_is_drawn_exactly_when_its_record_is_kept
    (g : Nat) (p : Pr g) (d : Dist g) :
    DrawsOne (maint g) (suff g) (uses g) p d ↔ ({placeOf g d} : Set (Fin (g + 1))) ⊆ maint g p := by
  constructor
  · rintro ⟨sigma, hsub, hs, _⟩
    exact Set.singleton_subset_iff.mpr (hsub hs)
  · intro h
    exact ⟨{placeOf g d}, h, Set.mem_singleton _, trivial⟩

/-- The protocol that keeps nothing draws nothing. -/
theorem in_the_world_of_several_places_the_protocol_that_keeps_nothing_draws_nothing (g : Nat)
    (d : Dist g) : ¬ DrawsOne (maint g) (suff g) (uses g) (pOf g (rowOf g ∅)) d := by
  intro h
  have h1 := Set.singleton_subset_iff.mp
    ((in_the_world_of_several_places_a_distinction_is_drawn_exactly_when_its_record_is_kept g _
      d).mp h)
  have h2 : placeOf g d ∈ kept g (pOf g (rowOf g ∅)) := Finset.mem_coe.mp h1
  rw [the_protocol_of_a_set_of_places_keeps_those_places] at h2
  exact absurd h2 (Finset.notMem_empty _)

/-- To hold the side of a carried place on all that is held, against the crossings at the carried
places, is to draw its distinction. The hinge of the one distinction, proved. -/
theorem in_the_world_of_several_places_to_hold_the_side_of_a_carried_place_is_to_draw_it (g : Nat)
    (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) (q : Pr g)
    (hm : MaintainsAgainst (crossingsAt g H) (heldAt g H) (reads g (dd g i)) (answered g q)) :
    DrawsOne (maint g) (suff g) (uses g) q (dd g i) := by
  have h := to_hold_a_distinction_at_a_state_against_the_crossings_a_protocol_must_keep_its_record
    g H q (dd g i) (by rw [the_distinction_of_a_place_has_that_place]; exact hi) (rowOf g H)
    (fun t ht => hm t ht (rowOf g H) (the_row_marked_at_the_carried_places_is_held g H))
  exact (in_the_world_of_several_places_a_distinction_is_drawn_exactly_when_its_record_is_kept g q
    (dd g i)).mpr (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr h))

/-- The assembly of pass 190 runs in the world of several places with every hypothesis proved, at
every interface and every carried place. -/
theorem in_the_world_of_several_places_the_assembly_of_pass_190_runs_with_every_hypothesis_proved
    (g : Nat) (H : Finset (Fin (g + 1))) (p : Pr g) (hk : kept g p = H) (i : Fin (g + 1))
    (hi : i ∈ H) :
    ∃ t ∈ crossingsAt g H, ∃ x, heldAt g H x ∧ ∃ e : Nat → Row g, e 0 = x ∧
      ∀ j, heldAt g H (e j) ∧ e (j + 1) = answered g p t (e j) ∧
        ToldApartByNoRun (crossingsAt g H) (reads g (dd g i)) (e j) x ∧
        reads g (dd g i) (e j) = oscillator (reads g (dd g i) x) (2 * j) ∧
        reads g (dd g i) (t (e j)) = oscillator (reads g (dd g i) x) (2 * j + 1) :=
  APFPaper5.K1.the_wave_without_end_from_the_hinge_of_one_distinction_the_forms_on_file_and_the_weaker_reading
    (crossingsAt g H) (heldAt g H) (reads g) (answered g) (maint g) (suff g) (uses g)
    (fun _ => True) (dd g i)
    (in_the_world_of_several_places_to_hold_the_side_of_a_carried_place_is_to_draw_it g H i hi)
    (fun d => {placeOf g d})
    (in_the_world_of_several_places_a_distinction_is_drawn_exactly_when_its_record_is_kept g)
    (Set.singleton_nonempty _)
    (every_record_kept_is_the_record_of_something_drawn g)
    (pOf g (rowOf g ∅))
    (fun d _ => in_the_world_of_several_places_the_protocol_that_keeps_nothing_draws_nothing g d)
    (fun t x => the_protocol_that_keeps_nothing_changes_no_side g (dd g i) t x)
    p (the_answer_puts_the_held_state_back_as_far_as_runs_of_crossings_can_tell g H p hk (dd g i))

end APFMark.Places
