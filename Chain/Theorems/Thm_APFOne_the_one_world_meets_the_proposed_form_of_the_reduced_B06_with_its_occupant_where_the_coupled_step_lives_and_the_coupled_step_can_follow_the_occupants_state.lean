/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_its_occupant_where_the_coupled_step_lives_and_the_coupled_step_can_follow_the_occupants_state
title: The one world meets the proposed form of the reduced B06, with the bill said of processes, with its occupant where the coupled step lives, carrying a tied pair's record and both modulators' sides; and the coupled step can follow the occupant's state, leaving the pair's record as it is
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The proof follows pass 220's, with the occupant of
 Def_APFOne_TheOccupantWhereTheCoupledStepLives.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld and its source data. Nothing
 is derived from the inputs. The proposed form's fidelity is NOT CERTIFIED. The clause on use is met by fiat.
statement: in words.
 1. A protocol of parts there keeps the pair's record if asked and the records of the places asked.
 2. The pair's record reads the pair's distinction; a place's record reads its side.
 3. For every part of the three distinctions the occupant carries, the protocol of that part draws exactly
    it; so every part is drawn alone, and the occupant's protocol draws exactly the three.
 4. A task is carried there exactly when its distinction is one of the occupant's three.
 5. The occupant's protocol is in the joint class, bills three records at most, no more than the
    capacity when the grid's capacity is at least one, and can follow the occupant's state.
 6. The one world meets the proposed form of the reduced B06 with the occupant there.
 7. The coupled step can follow the occupant's state, billing two records at most; it leaves every grid
    reading as it was, so the pair's distinction the occupant carries is unchanged by it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_its_occupant_carrying_a_tied_pairs_record_and_the_modulators_side
import Theorems.Thm_APFOne_the_one_world_meets_seven_of_the_eight_declared_forms_in_every_context_and_B05_wherever_the_rows_keep_their_own_places_the_modulators_among_them

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

theorem the_two_modulators_part_kept (H : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))) :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag
        APFMark.Inside.twoModulators
        (APFMark.Words.pOf APFMark.Inside.twoModulators
          (APFMark.Inside.marksAt APFMark.Inside.twoModulators H)).val.2 = H :=
  the_two_modulators_rows_keep_their_own_places H

/-- 1. What a protocol of parts keeps there. -/
theorem what_a_protocol_of_parts_keeps_where_the_coupled_step_lives (p0 : V3) (wg : Bool)
    (H : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))) (r : Rec gTwo) :
    r ∈ maint gTwo (pPartTwo p0 wg H) ↔
      (wg = true ∧ r = Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false)) ∨
        (∃ i ∈ H, r = Sum.inr i) := by
  show r ∈ (↑(keptByFragments (Rec := Rec) keptFrag gTwo (pairWord _ _).2) : Set (Rec gTwo)) ↔ _
  rw [Finset.mem_coe, what_a_paired_word_keeps, Finset.mem_union, the_grid_part_kept,
    the_two_modulators_part_kept]
  cases wg <;> simp [inlE, inrE, eq_comm]

/-- 2a. The pair's record reads the pair's distinction. -/
theorem the_pairs_record_reads_dGridTwo (p0 : V3) :
    Reads gTwo (Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false)) (dGridTwo p0).val :=
  Or.inl ⟨Sum.inr (p0, false), rfl, rfl⟩

/-- 2b. A place's record reads its side. -/
theorem the_places_record_reads_dMarksTwo (i : Fin (APFMark.Inside.twoModulators.dims.1 + 1)) :
    Reads gTwo (Sum.inr i) (dMarksTwo i).val :=
  Or.inr ⟨i, rfl, rfl⟩

/-- 3a. For every part of the occupant's three distinctions, the protocol of that part draws exactly it. -/
theorem the_protocol_of_a_part_draws_exactly_that_part_where_the_coupled_step_lives (p0 : V3)
    (S : Finset (Dist gTwo)) (hS : S ⊆ heldTwo p0) :
    APFPaper1.Source.DrawsExactly (maint gTwo) (suff gTwo) (uses gTwo) (fun _ => True)
      (pPartTwo p0 (decide (dGridTwo p0 ∈ S)) (Finset.univ.filter (fun i => dMarksTwo i ∈ S))) S := by
  refine ⟨?_, ?_⟩
  · intro D hD
    refine ⟨maint gTwo _, fun _ h => h, ?_, trivial⟩
    rcases Finset.mem_insert.mp (hS hD) with h | h
    · subst h
      exact ⟨_, (what_a_protocol_of_parts_keeps_where_the_coupled_step_lives p0 _ _ _).mpr
        (Or.inl ⟨decide_eq_true hD, rfl⟩), the_pairs_record_reads_dGridTwo p0⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Sum.inr i, (what_a_protocol_of_parts_keeps_where_the_coupled_step_lives p0 _ _ _).mpr
        (Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, rfl⟩),
        the_places_record_reads_dMarksTwo i⟩
  · rintro D _ ⟨sigma, hs, ⟨r, hr, hR⟩, _⟩
    rcases (what_a_protocol_of_parts_keeps_where_the_coupled_step_lives p0 _ _ r).mp (hs hr) with
      ⟨hg, rfl⟩ | ⟨i, hi, rfl⟩
    · have e : D = dGridTwo p0 :=
        Subtype.ext (a_record_reads_one_distinction gTwo _ D.val (dGridTwo p0).val hR
          (the_pairs_record_reads_dGridTwo p0))
      rw [e]; exact of_decide_eq_true hg
    · have e : D = dMarksTwo i :=
        Subtype.ext (a_record_reads_one_distinction gTwo _ D.val (dMarksTwo i).val hR
          (the_places_record_reads_dMarksTwo i))
      rw [e]; exact (Finset.mem_filter.mp hi).2

/-- 3b. Every part of what the occupant carries there is drawn alone. -/
theorem every_part_of_the_occupants_three_is_drawn_alone (p0 : V3) :
    APFPaper1.Source.EveryPartDrawnAlone (maint gTwo) (suff gTwo) (uses gTwo) (fun _ => True)
      (heldTwo p0) :=
  fun S hS => ⟨_, the_protocol_of_a_part_draws_exactly_that_part_where_the_coupled_step_lives p0 S hS⟩

/-- 3c. The occupant's protocol draws exactly the three. -/
theorem the_occupants_protocol_draws_exactly_the_three (p0 : V3) :
    APFPaper1.Source.DrawsExactly (maint gTwo) (suff gTwo) (uses gTwo) (fun _ => True)
      (pKeepTwo p0) (heldTwo p0) := by
  have h := the_protocol_of_a_part_draws_exactly_that_part_where_the_coupled_step_lives p0 (heldTwo p0)
    (fun _ h => h)
  have h1 : decide (dGridTwo p0 ∈ heldTwo p0) = true := decide_eq_true (Finset.mem_insert_self _ _)
  have h2 : Finset.univ.filter (fun i => dMarksTwo i ∈ heldTwo p0) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [h1, h2] at h
  exact h

/-- 4. A task is carried there exactly when its distinction is one of the occupant's three. -/
theorem a_task_is_carried_exactly_when_its_distinction_is_one_of_the_occupants_three (C : NNReal)
    (hr : Respects C) (p0 : V3) (t : APFB06.Task (InClass C gTwo)
      (APFB06.physicalDomain (InClass C gTwo) (Delta gTwo) (hr gTwo))) :
    t ∈ (alignTwo C hr p0).carried ↔
      APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t ∈ heldTwo p0 := by
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo))
      ((APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo)).symm d) ∈ heldTwo p0
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t, ht, Equiv.symm_apply_apply _ t⟩

/-- 5a. The occupant's protocol is in the joint class of what is carried there. -/
theorem the_occupants_protocol_there_is_in_the_joint_class (C : NNReal) (hr : Respects C) (p0 : V3) :
    pKeepTwo p0 ∈ APFB06.extensionalJoint (maint gTwo)
      (fun p s t => suff gTwo p s (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t))
      (fun p t s => uses gTwo p (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t) s)
      (alignTwo C hr p0).carried := by
  intro t ht
  exact (the_occupants_protocol_draws_exactly_the_three p0).1 _
    ((a_task_is_carried_exactly_when_its_distinction_is_one_of_the_occupants_three C hr p0 t).mp ht)

theorem the_two_modulators_capacity : APFMark.Words.cap APFMark.Inside.twoModulators = 2 := by
  show ((APFMark.Inside.twoModulators.dims.1 + 1 : ℕ) : NNReal) = 2
  have hd : APFMark.Inside.twoModulators.dims.1 = 1 := rfl
  rw [hd]; norm_num

/-- 5b. The occupant's protocol there bills three records at most, no more than the capacity. -/
theorem the_occupants_protocol_there_bills_no_more_than_the_capacity (C : NNReal) (hC : 1 ≤ C)
    (p0 : V3) : calibration gTwo (resource gTwo (pKeepTwo p0).val) ≤ cap C gTwo := by
  have hk : keptByFragments (Rec := Rec) keptFrag gTwo (pKeepTwo p0).val.2 =
      ({APFPaper6.TiedGrid.pairRec (0, 0) p0 false} : Finset APFPaper6.TiedGrid.Rc).map (inlE gTwo) ∪
        (Finset.univ : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))).map (inrE gTwo) := by
    have e := what_a_paired_word_keeps (0, 0) APFMark.Inside.twoModulators
      (if true = true then (APFPaper6.TiedGrid.pKeep p0).val else (APFPaper6.TiedGrid.pNone (0, 0)).val)
      (APFMark.Words.pOf APFMark.Inside.twoModulators
        (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)).val
    rw [the_grid_part_kept, the_two_modulators_part_kept] at e
    exact e
  have hd : APFMark.Inside.twoModulators.dims.1 = 1 := rfl
  have hcard : (keptByFragments (Rec := Rec) keptFrag gTwo (pKeepTwo p0).val.2).card ≤ 3 := by
    rw [hk]
    refine le_trans (Finset.card_union_le _ _) ?_
    simp only [Finset.card_map, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, hd]
    norm_num
  show (((keptByFragments (Rec := Rec) keptFrag gTwo (pKeepTwo p0).val.2).card : ℕ) : NNReal) ≤
    C + APFMark.Words.cap APFMark.Inside.twoModulators
  rw [the_two_modulators_capacity]
  calc (((keptByFragments (Rec := Rec) keptFrag gTwo (pKeepTwo p0).val.2).card : ℕ) : NNReal)
      ≤ ((3 : ℕ) : NNReal) := Nat.cast_le.mpr hcard
    _ = 1 + 2 := by norm_num
    _ ≤ C + 2 := add_le_add_left hC 2

/-- 5c. The occupant's protocol there can follow the occupant's state. -/
theorem the_occupants_protocol_there_can_follow_the_occupants_state (C : NNReal) (hC : 1 ≤ C)
    (p0 : V3) : InClass C gTwo (occTwo p0) (pKeepTwo p0).val := by
  refine ⟨?_, the_occupants_protocol_there_bills_no_more_than_the_capacity C hC p0⟩
  obtain ⟨zm, hzm⟩ := (APFMark.Words.every_wire_can_follow_every_state APFMark.Inside.twoModulators
    (APFMark.Inside.prWire APFMark.Inside.twoModulators.dims
      (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)) (occTwo p0).2).1
  refine ⟨((occTwo p0).1, zm), (executes_append step _ _ _ _).mpr ⟨occTwo p0, ?_, ?_⟩⟩
  · refine (a_grid_word_runs_in_the_one_world_exactly_as_alone APFMark.Inside.twoModulators
      (APFPaper6.TiedGrid.pKeep p0).val.2 (occTwo p0).2 (occTwo p0).1 (occTwo p0)).mpr ⟨?_, rfl⟩
    exact ⟨(occTwo p0).1, ⟨decide_eq_true rfl, rfl⟩, rfl⟩
  · exact (a_marks_word_runs_in_the_one_world_exactly_as_alone _ _ (occTwo p0).1 (occTwo p0).2
      ((occTwo p0).1, zm)).mpr ⟨hzm, rfl⟩

/-- 6. The one world meets the proposed form of the reduced B06, with the bill said of every process,
with its occupant where the coupled step lives. -/
theorem the_one_world_meets_the_proposed_form_with_its_occupant_where_the_coupled_step_lives
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := Rec) step resource calibration (cap C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      (actualJointTwo C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
  refine ⟨⟨⟨gTwo, alignTwo C hr p0⟩, Set.mem_singleton _, ?_, ?_, pKeepTwo p0,
    the_occupants_protocol_there_is_in_the_joint_class C hr p0,
    ⟨occTwo p0, the_occupants_protocol_there_can_follow_the_occupants_state C hC p0⟩, ?_, ?_⟩,
    fun g => ⟨?_, ?_, one_pos, every_word_of_the_one_world_bills_one_unit_a_record g, pNoneOne g, ?_⟩,
    fun g W x y hk hex f hf =>
      a_closed_word_that_keeps_no_record_changes_no_physical_distinction C hr g W x y hk hex f hf⟩
  · exact Finset.map_nonempty.mpr (Finset.insert_nonempty _ _)
  · refine le_trans (sInf_le ⟨pKeepTwo p0, the_occupants_protocol_there_is_in_the_joint_class C hr p0,
      rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr (the_occupants_protocol_there_bills_no_more_than_the_capacity C hC p0)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo))
      (maint gTwo) (suff gTwo) (uses gTwo) (fun _ : Dist gTwo => True) (pKeepTwo p0) _ (heldTwo p0)
      (a_task_is_carried_exactly_when_its_distinction_is_one_of_the_occupants_three C hr p0)
      (the_occupants_protocol_draws_exactly_the_three p0)
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo))
      (maint gTwo) (suff gTwo) (uses gTwo) (fun _ : Dist gTwo => True) _ (heldTwo p0)
      (a_task_is_carried_exactly_when_its_distinction_is_one_of_the_occupants_three C hr p0)
      (every_part_of_the_occupants_three_is_drawn_alone p0)
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C g) (Delta g) (hr g)) (maint g) (suff g) (uses g)
      (one_record_each_in_the_one_world g)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C g) (Delta g) (hr g)) (maint g) (suff g) (uses g) (fun _ : Dist g => True)
      (every_record_kept_in_the_one_world_is_drawn g)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C g) (Delta g) (hr g)) (maint g) (suff g) (uses g) (fun _ : Dist g => True)
      (pNoneOne g) ∅ ∅
      (fun t => ⟨fun ht => absurd ht (Finset.notMem_empty t),
        fun ht => absurd ht (Finset.notMem_empty _)⟩)
      (the_protocol_of_nothing_draws_exactly_nothing g)

/-- 7a. The coupled step can follow the occupant's state, billing two records at most. -/
theorem the_coupled_step_can_follow_the_occupants_state (C : NNReal) (p0 : V3) :
    InClass C gTwo (occTwo p0) ⟨gTwo, Word.single (Fr.knockBoth (0, 0))⟩ := by
  refine ⟨⟨act (Fr.knockBoth (0, 0)) (occTwo p0), ?_⟩, ?_⟩
  · exact ⟨_, ⟨trivial, rfl⟩, rfl⟩
  · have hsub : keptByFragments (Rec := Rec) keptFrag gTwo (Word.single (Fr.knockBoth (0, 0))) ⊆
        (Finset.univ : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))).map (inrE gTwo) := by
      intro r hr
      simp only [keptByFragments, Word.single, Finset.union_empty, keptFrag, Finset.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    show (((keptByFragments (Rec := Rec) keptFrag gTwo (Word.single (Fr.knockBoth (0, 0)))).card : ℕ) :
      NNReal) ≤ C + APFMark.Words.cap APFMark.Inside.twoModulators
    rw [the_two_modulators_capacity]
    calc (((keptByFragments (Rec := Rec) keptFrag gTwo (Word.single (Fr.knockBoth (0, 0)))).card : ℕ) :
          NNReal) ≤ ((2 : ℕ) : NNReal) := Nat.cast_le.mpr hcard
      _ = 2 := by norm_num
      _ ≤ C + 2 := le_add_of_nonneg_left (by simp)

/-- 7b. The coupled step leaves the pair's distinction the occupant carries as it was. -/
theorem the_coupled_step_leaves_the_occupants_pair_distinction_as_it_was (p0 : V3) :
    (dGridTwo p0).val (act (Fr.knockBoth (0, 0)) (occTwo p0)) = (dGridTwo p0).val (occTwo p0) :=
  (the_coupled_step_keeps_no_record_of_the_grid_and_changes_none gTwo (0, 0) (occTwo p0)).2.2 (0, 0)
    (Sum.inr (p0, false))

end APFOne
