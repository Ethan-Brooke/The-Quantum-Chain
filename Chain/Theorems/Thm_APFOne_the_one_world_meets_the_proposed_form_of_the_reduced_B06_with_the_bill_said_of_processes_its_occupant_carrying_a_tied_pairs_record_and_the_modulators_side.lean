/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_its_occupant_carrying_a_tied_pairs_record_and_the_modulators_side
title: The one world meets the proposed form of the reduced B06 with the bill said of every process, its occupant carrying one distinction of each half, a tied pair's record and the modulator's side, every part of which is drawn alone by some protocol
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 19:11 and 19:24 Pacific time: "Excellent - proceed. Let’s take
 time along the way to identify more cross ties between the worlds that we can use to make it more robust";
 "Ok proceed then". Directions. No ruling. The form is the proposed form of the reduced B06 with the bill
 said of every process (Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes), the one the tie world and
 the word-form world were each shown to meet. Its fidelity to B06 is NOT CERTIFIED: a named hypothesis.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld, with the distinctions and
 source data of the one world. Nothing is derived from the inputs. The clause on use is met by fiat; every
 task is tested; epsilon is one; the grid's capacity is at least one.
statement: in words.
 1. What a protocol of parts keeps: the pair's record if it reads the pair, and the modulator's place if it
    draws it.
 2. A task is carried exactly when its distinction is one of the occupant's two.
 3. For every part of the occupant's two distinctions, the protocol of that part draws exactly it; so the
    occupant's protocol draws exactly both, and every part is drawn alone.
 4. The occupant's protocol is in the joint class of what is carried, can follow the occupant's state,
    and bills no more than the capacity.
 5. A closed word that keeps no record changes no distinction of its context's physical domain.
 6. The one world meets the proposed form of the reduced B06 with the bill said of every process.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that Paper 5's obligation K1 is discharged.
-/
import Theorems.Thm_APFOne_the_one_worlds_protocols_one_record_each_every_record_drawn_and_a_protocol_that_draws_nothing
import Theorems.Thm_APFOne_in_the_one_world_each_distinction_is_fixed_by_what_can_follow_and_a_word_that_keeps_no_record_changes_no_record_of_the_grid_no_side_of_the_marks_and_no_distinction
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

theorem the_grid_part_kept (p0 : V3) (wg : Bool) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag (0, 0)
        (if wg then (APFPaper6.TiedGrid.pKeep p0).val else (APFPaper6.TiedGrid.pNone (0, 0)).val).2 =
      if wg then {APFPaper6.TiedGrid.pairRec (0, 0) p0 false} else ∅ := by
  cases wg
  · rfl
  · show {APFPaper6.TiedGrid.pairRec (0, 0) p0 false} ∪ ∅ = _
    simp

theorem the_marks_part_kept (wm : Bool) :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag APFMark.Inside.modulator
        (if wm then (APFMark.Words.pOf APFMark.Inside.modulator
            (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)).val
          else (APFMark.Words.pOf APFMark.Inside.modulator
            (APFMark.Inside.marksAt APFMark.Inside.modulator ∅)).val).2 =
      if wm then Finset.univ else ∅ := by
  cases wm
  · exact Finset.coe_eq_empty.mp
      (APFMark.Words.the_protocol_of_no_place_maintains_nothing APFMark.Inside.modulator)
  · ext i
    simp only [if_true, Finset.mem_univ, iff_true]
    exact Finset.mem_coe.mp (APFMark.Words.the_protocol_of_the_modulators_place_maintains_its_record i)

/-- 1. What a protocol of parts keeps. -/
theorem what_a_protocol_of_parts_keeps (p0 : V3) (wg wm : Bool) (r : Rec gOne) :
    r ∈ maint gOne (pPart p0 wg wm) ↔
      (wg = true ∧ r = Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false)) ∨
        (wm = true ∧ ∃ i, r = Sum.inr i) := by
  show r ∈ (↑(keptByFragments (Rec := Rec) keptFrag gOne (pairWord _ _).2) : Set (Rec gOne)) ↔ _
  rw [Finset.mem_coe, what_a_paired_word_keeps, Finset.mem_union, the_grid_part_kept, the_marks_part_kept]
  cases wg <;> cases wm <;> simp [inlE, inrE, eq_comm]

theorem the_pairs_record_reads_dGrid (p0 : V3) :
    Reads gOne (Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false)) (dGrid p0).val :=
  Or.inl ⟨Sum.inr (p0, false), rfl, rfl⟩

theorem the_places_record_reads_dMarks (i : Fin (APFMark.Inside.modulator.dims.1 + 1)) :
    Reads gOne (Sum.inr i) dMarks.val :=
  Or.inr ⟨i, by rw [Fin.eq_zero i]; rfl, rfl⟩

/-- 3a. For every part of the occupant's two distinctions, the protocol of that part draws exactly it. -/
theorem the_protocol_of_a_part_draws_exactly_that_part (p0 : V3) (S : Finset (Dist gOne))
    (hS : S ⊆ heldOne p0) :
    APFPaper1.Source.DrawsExactly (maint gOne) (suff gOne) (uses gOne) (fun _ => True)
      (pPart p0 (decide (dGrid p0 ∈ S)) (decide (dMarks ∈ S))) S := by
  refine ⟨?_, ?_⟩
  · intro D hD
    refine ⟨maint gOne _, fun _ h => h, ?_, trivial⟩
    rcases Finset.mem_insert.mp (hS hD) with h | h
    · subst h
      exact ⟨_, (what_a_protocol_of_parts_keeps p0 _ _ _).mpr (Or.inl ⟨decide_eq_true hD, rfl⟩),
        the_pairs_record_reads_dGrid p0⟩
    · rw [Finset.mem_singleton.mp h] at hD ⊢
      exact ⟨Sum.inr 0, (what_a_protocol_of_parts_keeps p0 _ _ _).mpr
        (Or.inr ⟨decide_eq_true hD, 0, rfl⟩), the_places_record_reads_dMarks 0⟩
  · rintro D _ ⟨sigma, hs, ⟨r, hr, hR⟩, _⟩
    rcases (what_a_protocol_of_parts_keeps p0 _ _ r).mp (hs hr) with ⟨hg, rfl⟩ | ⟨hm, i, rfl⟩
    · have e : D = dGrid p0 :=
        Subtype.ext (a_record_reads_one_distinction gOne _ D.val (dGrid p0).val hR
          (the_pairs_record_reads_dGrid p0))
      rw [e]; exact of_decide_eq_true hg
    · have e : D = dMarks :=
        Subtype.ext (a_record_reads_one_distinction gOne _ D.val dMarks.val hR
          (the_places_record_reads_dMarks i))
      rw [e]; exact of_decide_eq_true hm

/-- 3b. Every part of what the occupant carries is drawn alone. -/
theorem every_part_of_the_occupants_two_is_drawn_alone (p0 : V3) :
    APFPaper1.Source.EveryPartDrawnAlone (maint gOne) (suff gOne) (uses gOne) (fun _ => True)
      (heldOne p0) :=
  fun S hS => ⟨_, the_protocol_of_a_part_draws_exactly_that_part p0 S hS⟩

/-- 3c. The occupant's protocol draws exactly both. -/
theorem the_occupants_protocol_draws_exactly_both (p0 : V3) :
    APFPaper1.Source.DrawsExactly (maint gOne) (suff gOne) (uses gOne) (fun _ => True)
      (pKeepOne p0) (heldOne p0) := by
  have h := the_protocol_of_a_part_draws_exactly_that_part p0 (heldOne p0) (fun _ h => h)
  have h1 : dGrid p0 ∈ heldOne p0 := Finset.mem_insert_self _ _
  have h2 : dMarks ∈ heldOne p0 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [decide_eq_true h1, decide_eq_true h2] at h
  exact h

/-- 2. A task is carried exactly when its distinction is one of the occupant's two. -/
theorem a_task_is_carried_exactly_when_its_distinction_is_the_occupants (C : NNReal) (hr : Respects C)
    (p0 : V3) (t : APFB06.Task (InClass C gOne)
      (APFB06.physicalDomain (InClass C gOne) (Delta gOne) (hr gOne))) :
    t ∈ (alignOne C hr p0).carried ↔
      APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne) t ∈ heldOne p0 := by
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne))
      ((APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne)).symm d) ∈ heldOne p0
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne) t, ht, Equiv.symm_apply_apply _ t⟩

/-- 4a. The occupant's protocol is in the joint class of what is carried. -/
theorem the_occupants_protocol_is_in_the_joint_class (C : NNReal) (hr : Respects C) (p0 : V3) :
    pKeepOne p0 ∈ APFB06.extensionalJoint (maint gOne)
      (fun p s t => suff gOne p s (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne) t))
      (fun p t s => uses gOne p (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne) t) s)
      (alignOne C hr p0).carried := by
  intro t ht
  exact (the_occupants_protocol_draws_exactly_both p0).1 _
    ((a_task_is_carried_exactly_when_its_distinction_is_the_occupants C hr p0 t).mp ht)

/-- The occupant's protocol bills two units at most, no more than the capacity. -/
theorem the_occupants_protocol_bills_no_more_than_the_capacity (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    calibration gOne (resource gOne (pKeepOne p0).val) ≤ cap C gOne := by
  have hk : keptByFragments (Rec := Rec) keptFrag gOne (pKeepOne p0).val.2 =
      ({APFPaper6.TiedGrid.pairRec (0, 0) p0 false} : Finset APFPaper6.TiedGrid.Rc).map (inlE gOne) ∪
        (Finset.univ : Finset (Fin (APFMark.Inside.modulator.dims.1 + 1))).map (inrE gOne) := by
    have e := what_a_paired_word_keeps (0, 0) APFMark.Inside.modulator
      (if true = true then (APFPaper6.TiedGrid.pKeep p0).val else (APFPaper6.TiedGrid.pNone (0, 0)).val)
      (if true = true then (APFMark.Words.pOf APFMark.Inside.modulator
          (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)).val
        else (APFMark.Words.pOf APFMark.Inside.modulator
          (APFMark.Inside.marksAt APFMark.Inside.modulator ∅)).val)
    rw [the_grid_part_kept, the_marks_part_kept] at e
    exact e
  have hd : APFMark.Inside.modulator.dims.1 = 0 := rfl
  have hcard : (keptByFragments (Rec := Rec) keptFrag gOne (pKeepOne p0).val.2).card ≤ 2 := by
    rw [hk]
    refine le_trans (Finset.card_union_le _ _) ?_
    simp only [Finset.card_map, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, hd]
    norm_num
  show (((keptByFragments (Rec := Rec) keptFrag gOne (pKeepOne p0).val.2).card : ℕ) : NNReal) ≤
    C + APFMark.Words.cap APFMark.Inside.modulator
  have hcap : APFMark.Words.cap APFMark.Inside.modulator = 1 := by
    show ((APFMark.Inside.modulator.dims.1 + 1 : ℕ) : NNReal) = 1
    rw [hd]; norm_num
  rw [hcap]
  calc (((keptByFragments (Rec := Rec) keptFrag gOne (pKeepOne p0).val.2).card : ℕ) : NNReal)
      ≤ ((2 : ℕ) : NNReal) := Nat.cast_le.mpr hcard
    _ = 1 + 1 := by norm_num
    _ ≤ C + 1 := add_le_add_left hC 1

/-- 4b. The occupant's protocol can follow the occupant's state. -/
theorem the_occupants_protocol_can_follow_the_occupants_state (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    InClass C gOne (occ p0) (pKeepOne p0).val := by
  refine ⟨?_, the_occupants_protocol_bills_no_more_than_the_capacity C hC p0⟩
  obtain ⟨zm, hzm⟩ := (APFMark.Words.every_wire_can_follow_every_state APFMark.Inside.modulator
    (APFMark.Inside.prWire APFMark.Inside.modulator.dims
      (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)) (occ p0).2).1
  refine ⟨((occ p0).1, zm), (executes_append step _ _ _ _).mpr ⟨occ p0, ?_, ?_⟩⟩
  · refine (a_grid_word_runs_in_the_one_world_exactly_as_alone APFMark.Inside.modulator
      (APFPaper6.TiedGrid.pKeep p0).val.2 (occ p0).2 (occ p0).1 (occ p0)).mpr ⟨?_, rfl⟩
    exact ⟨(occ p0).1, ⟨decide_eq_true rfl, rfl⟩, rfl⟩
  · exact (a_marks_word_runs_in_the_one_world_exactly_as_alone _ _ (occ p0).1 (occ p0).2
      ((occ p0).1, zm)).mpr ⟨hzm, rfl⟩

/-- 5. A closed word that keeps no record changes no distinction of its context's physical domain. -/
theorem a_closed_word_that_keeps_no_record_changes_no_physical_distinction (C : NNReal) (hr : Respects C)
    (g : Ctx) (W : Word Fr g g) (x y : St g) (hk : keptByFragments (Rec := Rec) keptFrag g W = ∅)
    (hex : Executes step W x y) (f : APFB01.PhysicalState (InClass C g) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClass C g) (Delta g) (hr g)) :
    f (APFB01.physicalClass (InClass C g) y) = f (APFB01.physicalClass (InClass C g) x) := by
  obtain ⟨d, rfl⟩ := hf
  show d.val y = d.val x
  exact a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world g W x y hk hex d.val
    d.property

/-- 6. The one world meets the proposed form of the reduced B06 with the bill said of every process. -/
theorem the_one_world_meets_the_proposed_form_with_the_bill_said_of_processes (C : NNReal) (hC : 1 ≤ C)
    (p0 : V3) :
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
      (actualJoint C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
  refine ⟨⟨⟨gOne, alignOne C hr p0⟩, Set.mem_singleton _, ?_, ?_, pKeepOne p0,
    the_occupants_protocol_is_in_the_joint_class C hr p0,
    ⟨occ p0, the_occupants_protocol_can_follow_the_occupants_state C hC p0⟩, ?_, ?_⟩,
    fun g => ⟨?_, ?_, one_pos, every_word_of_the_one_world_bills_one_unit_a_record g, pNoneOne g, ?_⟩,
    fun g W x y hk hex f hf =>
      a_closed_word_that_keeps_no_record_changes_no_physical_distinction C hr g W x y hk hex f hf⟩
  · exact Finset.map_nonempty.mpr (Finset.insert_nonempty _ _)
  · refine le_trans (sInf_le ⟨pKeepOne p0, the_occupants_protocol_is_in_the_joint_class C hr p0, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr (the_occupants_protocol_bills_no_more_than_the_capacity C hC p0)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne))
      (maint gOne) (suff gOne) (uses gOne) (fun _ : Dist gOne => True) (pKeepOne p0) _ (heldOne p0)
      (a_task_is_carried_exactly_when_its_distinction_is_the_occupants C hr p0)
      (the_occupants_protocol_draws_exactly_both p0)
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne))
      (maint gOne) (suff gOne) (uses gOne) (fun _ : Dist gOne => True) _ (heldOne p0)
      (a_task_is_carried_exactly_when_its_distinction_is_the_occupants C hr p0)
      (every_part_of_the_occupants_two_is_drawn_alone p0)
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

end APFOne
