/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_one_place_meets_the_proposed_form_of_the_reduced_B06_and_said_of_every_process_the_sentence_on_keeping_no_record_fails_only_for_what_erases
title: The world of one place meets this seat's proposed form of the reduced B06, sentences 1 to 9; and with what is kept read on every process as the mark left when it is given nothing, a process that leaves no mark changes no value unless it leaves everything unmarked, as the eraser does
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-26, 05:41 Pacific time ("Yes, make the world"). The page that
 session EthanBrooke-01WrrBvt filed for this seat on 2026-11-25
 (TEE_UP_for_the_builder_seat_a_mark_world_that_meets_the_declared_forms_what_exists_what_is_asked_and_what_may_not_be_said).
 CONSULTED FIRST. Def_APF_B06_DeclaredInput_r2_proposed (this seat's proposed form of the reduced B06,
 sentences 1 to 9; a proposal and not a live node) with Def_APFPaper1_DrawsExactly,
 Def_APFPaper1_OneRecordEach and Def_APFPaper1_DrawingIsKeeping.
 Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06 (this seat's, 2026-11-20), whose
 order of proof is followed. Thm_APFMark_the_world_of_one_place_meets_the_declared_forms_... (this pass)
 for the lemmas on the protocols. Thm_APFMark_a_step_with_no_mark_changes_no_value_... (pass 191) for:
 what a place left open makes of an arrangement goes by its value.
status: PART 1 is said of SUPPLIED data (Def_APFMark_TheWorldOfOnePlace). The form met is a PROPOSED form
 of this seat's; no declared form of the reduced B06 is a live node. PART 2 is arithmetic on the
 archive's arrangements, said of every arrangement with a place left open; the reading it tests, that
 what a process keeps is the mark left when it is given nothing, is a TYPING CHOICE and is not ruled.
 Nothing here follows from the declared forms.
statement: PART 1. Every task of the world is carried by the occupant; any two tasks are one; the protocol
 of the blank keeps no record and draws exactly nothing; the protocol of the mark draws exactly what the
 occupant carries; every part of what the occupant carries is drawn alone; one record each and every
 record drawn, said of tasks; the proposed form of the reduced B06. PART 2. A process that leaves no
 mark when given nothing and takes no mark away changes no value; a process that leaves no mark when
 given nothing changes no value or leaves everything unmarked; the eraser leaves no mark when given
 nothing and takes a mark away; the crossing leaves a mark when given nothing; two crossings leave no
 mark and change no value.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFMark_the_world_of_one_place_meets_the_declared_forms_with_the_one_minimum_said_of_what_is_kept_and_where_a_form_fails_in_it

set_option autoImplicit false
namespace APFMark.OnePlace

open LawsOfForm

/-! ## Part 1. The proposed form of the reduced B06 -/

theorem any_two_tasks_are_one (g : Unit)
    (t u : APFB06.Task (follows g) (APFB06.physicalDomain (follows g) (Delta g)
      (the_distinction_is_fixed_by_what_can_follow g))) : t = u :=
  (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g)).injective
    (Subtype.ext
      (((APFB06.taskEquiv (follows g) (Delta g)
          (the_distinction_is_fixed_by_what_can_follow g)) t).property.trans
        ((APFB06.taskEquiv (follows g) (Delta g)
          (the_distinction_is_fixed_by_what_can_follow g)) u).property.symm))

theorem every_task_is_carried_by_the_occupant
    (t : APFB06.Task (follows ()) (APFB06.physicalDomain (follows ()) (Delta ())
      (the_distinction_is_fixed_by_what_can_follow ()))) :
    t ∈ (alignA the_distinction_is_fixed_by_what_can_follow).carried := by
  show t ∈ heldD.map (APFB06.taskEquiv (follows ()) (Delta ())
    (the_distinction_is_fixed_by_what_can_follow ())).symm.toEmbedding
  exact Finset.mem_map.mpr ⟨theDistinction (), Finset.mem_singleton_self _,
    any_two_tasks_are_one () _ t⟩

theorem the_protocol_of_the_blank_keeps_no_record (g : Unit) :
    kept g (pOf g Form.blank) = ∅ := by
  rw [what_a_protocol_keeps]
  rfl

theorem the_protocol_of_the_blank_draws_exactly_nothing (g : Unit) :
    APFPaper1.Source.DrawsExactly (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t) s)
      (fun _ => True) (pOf g Form.blank) ∅ := by
  refine ⟨fun t ht => absurd ht (Finset.notMem_empty t), ?_⟩
  rintro t _ ⟨sigma, hs, hsuff, _⟩
  have h0 : () ∈ (↑(kept g (pOf g Form.blank)) : Set Unit) := hs hsuff
  rw [the_protocol_of_the_blank_keeps_no_record] at h0
  exact absurd (Finset.mem_coe.mp h0) (Finset.notMem_empty _)

theorem the_protocol_of_the_mark_draws_exactly_what_the_occupant_carries :
    APFPaper1.Source.DrawsExactly (maint ())
      (fun p s t => suff () p s
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t))
      (fun p t s => uses () p
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t) s)
      (fun _ => True) (pOf () marked)
      (alignA the_distinction_is_fixed_by_what_can_follow).carried :=
  ⟨fun _ _ => ⟨maint () (pOf () marked), fun _ hr => hr,
    the_record_is_in_the_protocol_of_the_mark (), trivial⟩,
    fun t _ _ => every_task_is_carried_by_the_occupant t⟩

theorem every_part_of_what_the_occupant_carries_is_drawn_alone :
    APFPaper1.Source.EveryPartDrawnAlone (maint ())
      (fun p s t => suff () p s
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t))
      (fun p t s => uses () p
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t) s)
      (fun _ => True) (alignA the_distinction_is_fixed_by_what_can_follow).carried := by
  intro S _
  rcases S.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · exact ⟨pOf () Form.blank, the_protocol_of_the_blank_draws_exactly_nothing ()⟩
  · refine ⟨pOf () marked, fun _ _ => ⟨maint () (pOf () marked), fun _ hr => hr,
      the_record_is_in_the_protocol_of_the_mark (), trivial⟩, fun t _ _ => ?_⟩
    rw [any_two_tasks_are_one () t t0]
    exact ht0

theorem said_of_tasks_a_distinction_is_recorded_one_way (g : Unit) :
    APFPaper1.Source.OneRecordEach (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t)
        s) := by
  refine ⟨fun _ => {()}, fun p t => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, hsuff, _⟩ r _
    cases r
    exact hs hsuff
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton ()), trivial⟩

theorem said_of_tasks_every_record_kept_is_the_record_of_something_drawn (g : Unit) :
    APFPaper1.Source.EveryRecordIsDrawn (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t) s)
      (fun _ => True) := by
  intro p r hr
  cases r
  refine ⟨{(APFB06.taskEquiv (follows g) (Delta g)
    (the_distinction_is_fixed_by_what_can_follow g)).symm (theDistinction g)},
    Finset.singleton_nonempty _, fun _ _ => trivial, ?_, ?_⟩
  · intro t _
    exact ⟨maint g p, fun _ h => h, hr, trivial⟩
  · intro q hq
    obtain ⟨sigma, hs, hsuff, _⟩ := hq _ (Finset.mem_singleton_self _)
    exact hs hsuff

/-- The world meets this seat's proposed form of the reduced B06, sentences 1 to 9, with every task
tested and epsilon one. -/
theorem the_world_of_one_place_meets_the_proposed_form_of_the_reduced_B06 :
    APFB06.AmendedB06_20261118_proposed follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g)
        (the_distinction_is_fixed_by_what_can_follow g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t) s))
      wholeRes calibration cap (actualJoint the_distinction_is_fixed_by_what_can_follow) maint
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hserve : pOf () marked ∈ APFB06.extensionalJoint (maint ())
      (fun p s t => suff () p s
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t))
      (fun p t s => uses () p
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t) s)
      (alignA the_distinction_is_fixed_by_what_can_follow).carried :=
    the_protocol_of_the_mark_draws_exactly_what_the_occupant_carries.1
  have hb : calibration () (wholeRes () (pOf () marked)) ≤ cap () := by
    show (((kept () (pOf () marked)).card : ℕ) : NNReal) ≤ 1
    rw [the_protocol_of_the_mark_keeps_the_record, Finset.card_singleton]
    simp
  refine ⟨⟨⟨(), alignA the_distinction_is_fixed_by_what_can_follow⟩, Set.mem_singleton _, ?_, ?_,
    pOf () marked, hserve, ⟨Form.blank, ?_⟩,
    the_protocol_of_the_mark_draws_exactly_what_the_occupant_carries,
    every_part_of_what_the_occupant_carries_is_drawn_alone⟩, fun g =>
    ⟨said_of_tasks_a_distinction_is_recorded_one_way g,
      said_of_tasks_every_record_kept_is_the_record_of_something_drawn g,
      ⟨one_pos, kept g, fun p => rfl, fun p => ?_⟩, pOf g Form.blank,
      the_protocol_of_the_blank_draws_exactly_nothing g⟩⟩
  · exact Finset.map_nonempty.mpr ⟨theDistinction (), Finset.mem_singleton_self _⟩
  · refine le_trans (sInf_le ⟨pOf () marked, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb
  · show value (Form.beside marked Form.blank) = true
    rfl
  · rw [the_bill_is_the_number_of_records_kept, one_mul]

/-! ## Part 2. What is kept, read on every process -/

/-- A process that leaves no mark when it is given nothing, and takes no mark away, changes no
value. -/
theorem a_process_that_leaves_no_mark_when_given_nothing_and_takes_none_away_changes_no_value
    (c : Hole) (h0 : value (fill c Form.blank) = false) (h1 : value (fill c marked) = true)
    (x : Form) : value (fill c x) = value x := by
  cases hx : value x
  · rw [what_a_hole_makes_of_an_arrangement_goes_by_its_value c x Form.blank (hx.trans rfl), h0]
  · rw [what_a_hole_makes_of_an_arrangement_goes_by_its_value c x marked (hx.trans rfl), h1]

/-- A process that leaves no mark when it is given nothing changes no value, or it leaves everything
unmarked. -/
theorem a_process_that_leaves_no_mark_when_given_nothing_changes_no_value_or_leaves_everything_unmarked
    (c : Hole) (h0 : value (fill c Form.blank) = false) :
    (∀ x : Form, value (fill c x) = value x) ∨ ∀ x : Form, value (fill c x) = false := by
  cases h1 : value (fill c marked)
  · right
    intro x
    cases hx : value x
    · rw [what_a_hole_makes_of_an_arrangement_goes_by_its_value c x Form.blank (hx.trans rfl), h0]
    · rw [what_a_hole_makes_of_an_arrangement_goes_by_its_value c x marked (hx.trans rfl), h1]
  · left
    exact a_process_that_leaves_no_mark_when_given_nothing_and_takes_none_away_changes_no_value
      c h0 h1

/-- The eraser leaves no mark when it is given nothing, and it takes a mark away. -/
theorem the_eraser_leaves_no_mark_when_given_nothing_and_takes_a_mark_away :
    value (fill (Hole.under (Hole.before Hole.here marked)) Form.blank) = false ∧
      value marked = true ∧
      value (fill (Hole.under (Hole.before Hole.here marked)) marked) = false := by
  decide

/-- The crossing leaves a mark when it is given nothing. -/
theorem the_crossing_leaves_a_mark_when_given_nothing :
    value (fill (Hole.under Hole.here) Form.blank) = true := by
  decide

/-- Two crossings leave no mark when given nothing, and change no value. -/
theorem two_crossings_leave_no_mark_when_given_nothing_and_change_no_value :
    value (fill (Hole.under (Hole.under Hole.here)) Form.blank) = false ∧
      ∀ x : Form, value (fill (Hole.under (Hole.under Hole.here)) x) = value x := by
  refine ⟨by decide, fun x => ?_⟩
  show (!(!(value x))) = value x
  exact Bool.not_not _

end APFMark.OnePlace
