/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_marks_in_word_form_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_the_alignment_shown_being_the_modulators_one_place
title: The world of marks in word form meets this seat's proposed form of the reduced B06 with its seventh sentence said of every process: every word bills one unit for each record it keeps and nothing else, and a closed word that keeps no record changes no distinction; the alignment shown is the modulator's one place, carried
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:22 Pacific time: "proceed - check sib note first". A direction.
 No ruling. Target T5 of THE ONE PLAN. Sib's message 011 of 13:55, item 4, asks it: "Does the world of
 marks with anything inside, or the wired world of pass 208, meet `AmendedB06_proposed_bill_on_processes`?
 If so node S holds of it at once by my Part 1."
 CONSULTED FIRST. Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, in full. This seat's proof of
 the proposed form for the world of pass 203 (read in full; the parts on one record each and on every
 record drawn are carried here line for line) and the proof for the mark world of 2026-11-20 on words (its
 outline and its last-sentence theorem). Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
 (statements). NOT CONSULTED: Sib's node S files, which this seat has not built; the seeker seat's Lean.
status: every theorem is said of SUPPLIED data, the world in word form of this pass. THE FORM MET IS THIS
 SEAT'S PROPOSED FORM AND IS NOT A DECLARED FORM; its fidelity is not certified. What a wire keeps is this
 seat's typing (the sides it can change). The first conjunct of the form asks for one alignment and it is
 shown at the modulator's one place. IT IS NOT SHOWN, and in a context where one place reads another
 place's own cell it is not expected, that every part of what an occupant carries there is drawn alone:
 under this keeping the protocol of a place also keeps the record of any place whose side it can change.
 The clause on use is met by fiat. The eight declared forms have NOT been run over this world. Nothing is
 derived from the declared inputs.
statement: PART 1. What the protocol of a row maintains; a protocol can change every side at whose own cell
 it leaves a mark; the protocol of no place maintains nothing; the protocol of the modulator's place
 maintains its record. PART 2. A distinction is recorded one way; every record kept is the record of
 something drawn. PART 3. The modulator has one distinction; the two protocols of its place draw exactly
 its distinction and exactly nothing; every part is drawn alone there. PART 4. A task is carried exactly
 when its distinction is; the protocol is in the joint class; a closed word that keeps no record changes
 no distinction of its context, on the physical domain. PART 5. The form.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that node S holds of this world: that takes Sib's theorem, which is not in
 this tree.
-/
import Definitions.Def_APFMark_TheSourceDataOfTheWorldOfMarksInWordForm
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation
open APFMark.Inside (Wire runWire sideAt canChangeSide modulator placeOf dd heldOf marksAt)

/-! ## Part 1. What a protocol maintains -/

/-- What the protocol of a row maintains: the record of each place whose side its wire can change. -/
theorem what_the_protocol_of_a_row_maintains (g : Ctx) (a : APFMark.Places.Row g.dims.1)
    (i : Fin (g.dims.1 + 1)) :
    i ∈ maint g (pOf g a) ↔
      i ∈ canChangeSide g (APFMark.Inside.runPr g (APFMark.Inside.pOf g a)) := by
  have e : runWire g.dims (APFMark.Inside.prWire g.dims a) =
      APFMark.Inside.runPr g (APFMark.Inside.pOf g a) :=
    funext (APFMark.Inside.every_protocol_is_a_wire g a)
  have hm : i ∈ maint g (pOf g a) ↔
      i ∈ keptFrag g g g (Fr.wire g (APFMark.Inside.prWire g.dims a)) ∪ ∅ := Iff.rfl
  rw [hm, Finset.union_empty, what_a_wire_keeps, e]

/-- A protocol can change every side at whose own cell it leaves a mark: where it leaves the mark the
side reads marked whatever was there, and some state has that side unmarked. -/
theorem a_protocol_can_change_every_side_at_whose_own_cell_it_leaves_a_mark (g : Ctx)
    (p : APFMark.Inside.Pr g) (i : Fin (g.dims.1 + 1)) (h : i ∈ APFMark.Inside.kept g p) :
    i ∈ canChangeSide g (APFMark.Inside.runPr g p) := by
  obtain ⟨z, hz⟩ := g.free (fun _ => false)
  refine ⟨z, ?_⟩
  rw [APFMark.Inside.where_a_protocol_keeps_the_record_of_a_place_its_side_is_marked_whatever_is_inside
    g p i h z, hz i]
  decide

/-- The protocol of no place maintains nothing. -/
theorem the_protocol_of_no_place_maintains_nothing (g : Ctx) :
    maint g (pOf g (marksAt g ∅)) = ∅ := by
  ext i
  rw [what_the_protocol_of_a_row_maintains,
    APFMark.Inside.a_protocol_that_keeps_no_record_can_change_no_side g
      (APFMark.Inside.pOf g (marksAt g ∅))
      (APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places g ∅)]

/-- The protocol of the modulator's place maintains its record. -/
theorem the_protocol_of_the_modulators_place_maintains_its_record
    (i : Fin (modulator.dims.1 + 1)) :
    i ∈ maint modulator (pOf modulator (marksAt modulator Finset.univ)) := by
  rw [what_the_protocol_of_a_row_maintains]
  apply a_protocol_can_change_every_side_at_whose_own_cell_it_leaves_a_mark
  rw [APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places]
  exact Finset.mem_univ i

/-! ## Part 2. One record each; every record drawn -/

/-- A distinction is recorded one way: its record is that of its place, the same in every protocol,
and a protocol draws it exactly when it keeps that record. -/
theorem a_distinction_is_recorded_one_way (g : Ctx) :
    APFPaper1.Source.OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun d => {placeOf g d}, fun p d => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, hsuff, _⟩ r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hs hsuff
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton _), trivial⟩

/-- Every record a protocol keeps is the record of something it draws: the distinction of that
place. -/
theorem every_record_kept_is_the_record_of_something_drawn (g : Ctx) :
    APFPaper1.Source.EveryRecordIsDrawn (maint g) (suff g) (uses g) (fun _ => True) := by
  intro p r hr
  refine ⟨{dd g r}, Finset.singleton_nonempty _, fun _ _ => trivial, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    refine ⟨maint g p, fun _ h => h, ?_, trivial⟩
    show placeOf g (dd g r) ∈ maint g p
    rw [APFMark.Inside.the_distinction_of_a_place_has_that_place]
    exact hr
  · intro q hq
    obtain ⟨sigma, hs, hsuff, _⟩ := hq (dd g r) (Finset.mem_singleton_self _)
    have h1 : placeOf g (dd g r) ∈ sigma := hsuff
    rw [APFMark.Inside.the_distinction_of_a_place_has_that_place] at h1
    exact hs h1

/-! ## Part 3. The modulator's one place -/

/-- The modulator has one distinction: the side of its place. -/
theorem the_modulator_has_one_distinction (d : Dist modulator) : d = dd modulator 0 := by
  have h := APFMark.Inside.a_distinction_is_the_distinction_of_its_place modulator d
  have h0 : placeOf modulator d = 0 := Fin.eq_zero _
  rw [h0] at h
  exact h

/-- The protocol of the modulator's place draws exactly the distinction of that place. -/
theorem the_protocol_of_the_modulators_place_draws_exactly_its_distinction :
    APFPaper1.Source.DrawsExactly (maint modulator) (suff modulator) (uses modulator)
      (fun _ => True) (pOf modulator (marksAt modulator Finset.univ))
      (heldOf modulator Finset.univ) := by
  refine ⟨fun d _ => ⟨maint modulator (pOf modulator (marksAt modulator Finset.univ)),
    fun _ h => h, the_protocol_of_the_modulators_place_maintains_its_record _, trivial⟩, ?_⟩
  intro d _ _
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, (the_modulator_has_one_distinction d).symm⟩

/-- The protocol of no place draws exactly nothing. -/
theorem the_protocol_of_no_place_draws_exactly_nothing (g : Ctx) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True)
      (pOf g (marksAt g ∅)) ∅ := by
  refine ⟨fun d hd => absurd hd (Finset.notMem_empty d), ?_⟩
  rintro d _ ⟨sigma, hs, hsuff, _⟩
  have h : placeOf g d ∈ maint g (pOf g (marksAt g ∅)) := hs hsuff
  rw [the_protocol_of_no_place_maintains_nothing] at h
  exact absurd h (Set.notMem_empty _)

/-- At the modulator every part of what the occupant carries is drawn alone: the part is nothing, or it
is the one distinction. -/
theorem at_the_modulator_every_part_of_what_the_occupant_carries_is_drawn_alone :
    APFPaper1.Source.EveryPartDrawnAlone (maint modulator) (suff modulator) (uses modulator)
      (fun _ => True) (heldOf modulator Finset.univ) := by
  intro S _
  rcases S.eq_empty_or_nonempty with h | ⟨e, he⟩
  · rw [h]
    exact ⟨pOf modulator (marksAt modulator ∅),
      the_protocol_of_no_place_draws_exactly_nothing modulator⟩
  · have hS : S = heldOf modulator Finset.univ := by
      ext d
      constructor
      · intro _
        exact Finset.mem_image.mpr
          ⟨0, Finset.mem_univ _, (the_modulator_has_one_distinction d).symm⟩
      · intro _
        rw [the_modulator_has_one_distinction d, ← the_modulator_has_one_distinction e]
        exact he
    rw [hS]
    exact ⟨pOf modulator (marksAt modulator Finset.univ),
      the_protocol_of_the_modulators_place_draws_exactly_its_distinction⟩

/-! ## Part 4. The alignment, the joint class and the last sentence -/

theorem a_task_is_carried_exactly_when_its_distinction_is (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1)))
    (t : APFB06.Task (InClass g) (APFB06.physicalDomain (InClass g) (Delta g)
      (each_distinction_is_fixed_by_what_can_follow g))) :
    t ∈ (alignOf each_distinction_is_fixed_by_what_can_follow g H).carried ↔
      APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t ∈
        heldOf g H := by
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      ((APFB06.taskEquiv (InClass g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g)).symm d) ∈ heldOf g H
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t,
        ht, Equiv.symm_apply_apply _ t⟩

/-- The protocol of the modulator's place is in the joint class of what the occupant carries there. -/
theorem the_protocol_of_the_modulators_place_is_in_the_joint_class :
    pOf modulator (marksAt modulator Finset.univ) ∈ APFB06.extensionalJoint (maint modulator)
      (fun p s t => suff modulator p s
        (APFB06.taskEquiv (InClass modulator) (Delta modulator)
          (each_distinction_is_fixed_by_what_can_follow modulator) t))
      (fun p t s => uses modulator p
        (APFB06.taskEquiv (InClass modulator) (Delta modulator)
          (each_distinction_is_fixed_by_what_can_follow modulator) t) s)
      (alignOf each_distinction_is_fixed_by_what_can_follow modulator Finset.univ).carried :=
  fun _ _ => ⟨maint modulator (pOf modulator (marksAt modulator Finset.univ)), fun _ h => h,
    the_protocol_of_the_modulators_place_maintains_its_record _, trivial⟩

/-- A word that begins and ends in a context and keeps no record changes how no distinction of that
context's domain reads: the last sentence of the form, on the physical domain. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context (g : Ctx)
    (W : Word Fr g g) (x y : St g)
    (hk : keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g W = ∅)
    (hex : Executes step W x y) (f : APFB01.PhysicalState (InClass g) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClass g) (Delta g)
      (each_distinction_is_fixed_by_what_can_follow g)) :
    f (APFB01.physicalClass (InClass g) y) = f (APFB01.physicalClass (InClass g) x) := by
  obtain ⟨d, rfl⟩ := hf
  show d.val y = d.val x
  exact a_closed_word_that_keeps_no_record_changes_no_distinction g W x y hk hex d.val d.property

/-! ## Part 5. The form -/

/-- The world of marks in word form meets the proposed form of the reduced B06 with the bill said of
every process, with every task tested and epsilon one. The alignment shown is the modulator's one
place, carried. -/
theorem the_world_of_marks_in_word_form_meets_the_proposed_form_with_the_bill_said_of_processes :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := fun g => Fin (g.dims.1 + 1)) step
      resource calibration cap
      (fun g => APFB06.physicalDomain (InClass g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g)
            t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g)
            t) s))
      (actualJoint each_distinction_is_fixed_by_what_can_follow) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t)
        s)
      (fun _ _ => True) (fun _ => 1) := by
  refine ⟨⟨⟨modulator, alignOf each_distinction_is_fixed_by_what_can_follow modulator Finset.univ⟩,
    ⟨modulator, Finset.univ, rfl⟩, ?_, ?_, pOf modulator (marksAt modulator Finset.univ),
    the_protocol_of_the_modulators_place_is_in_the_joint_class,
    ⟨((fun _ => Form.blank, fun _ => Form.blank) : St modulator),
      every_wire_can_follow_every_state modulator _ _⟩, ?_, ?_⟩,
    fun g => ⟨?_, ?_, one_pos, every_word_bills_one_unit_a_record g,
      pOf g (marksAt g ∅), ?_⟩,
    fun g W x y hk hex f hf =>
      a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context g W x y hk hex f
        hf⟩
  · exact Finset.map_nonempty.mpr (Finset.univ_nonempty.image (dd modulator))
  · refine le_trans (sInf_le ⟨pOf modulator (marksAt modulator Finset.univ),
      the_protocol_of_the_modulators_place_is_in_the_joint_class, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr (every_word_bills_no_more_than_the_capacity modulator _)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass modulator) (Delta modulator)
        (each_distinction_is_fixed_by_what_can_follow modulator))
      (maint modulator) (suff modulator) (uses modulator) (fun _ : Dist modulator => True)
      (pOf modulator (marksAt modulator Finset.univ)) _ (heldOf modulator Finset.univ)
      (a_task_is_carried_exactly_when_its_distinction_is modulator Finset.univ)
      the_protocol_of_the_modulators_place_draws_exactly_its_distinction
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass modulator) (Delta modulator)
        (each_distinction_is_fixed_by_what_can_follow modulator))
      (maint modulator) (suff modulator) (uses modulator) (fun _ : Dist modulator => True) _
      (heldOf modulator Finset.univ)
      (a_task_is_carried_exactly_when_its_distinction_is modulator Finset.univ)
      at_the_modulator_every_part_of_what_the_occupant_carries_is_drawn_alone
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (a_distinction_is_recorded_one_way g)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (fun _ : Dist g => True)
      (every_record_kept_is_the_record_of_something_drawn g)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (fun _ : Dist g => True) (pOf g (marksAt g ∅)) ∅ ∅
      (fun t => ⟨fun ht => absurd ht (Finset.notMem_empty t),
        fun ht => absurd ht (Finset.notMem_empty _)⟩)
      (the_protocol_of_no_place_draws_exactly_nothing g)

end APFMark.Words
