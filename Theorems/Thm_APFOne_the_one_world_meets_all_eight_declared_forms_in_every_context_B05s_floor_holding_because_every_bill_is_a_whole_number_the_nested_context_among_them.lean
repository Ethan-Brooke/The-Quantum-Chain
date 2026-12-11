/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_the_one_world_meets_all_eight_declared_forms_in_every_context_B05s_floor_holding_because_every_bill_is_a_whole_number_the_nested_context_among_them
title: The one world meets all eight declared forms in every context; B05's floor of one holds at every context because every bill is a whole number, the nested context among them, where one place reads another's cell and a row keeps more than its own places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The forms as Def_APFOne_TheEightDeclaredFormsOfTheOneWorld says them; B05 as
 Def_APF_B05_DeclaredInput_r2 says it, with every distinction tested and epsilon one.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld and its source data. Nothing
 is derived from the inputs. B06 is read off the proposed form of pass 220, whose fidelity is NOT
 CERTIFIED. The clause on use is met by fiat. This closes the case that pass 221 left open: B05 at a
 context whose rows keep more than their own places.
statement: in words.
 1. Every bill of the one world is a whole number: the number of records kept.
 2. So B05's floor of one holds at every context of the one world.
 3. So the one world meets B05 as declared, with every distinction tested and epsilon one.
 4. So the one world meets all eight declared forms in every context.
 5. In the nested context, where the second place reads the first place's own cell inside its mark, the
    row that marks the first place alone also keeps the second place's record.
 6. So the nested context's rows do not keep their own places.
 7. B05's floor holds there all the same.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFOne_the_one_world_meets_seven_of_the_eight_declared_forms_in_every_context_and_B05_wherever_the_rows_keep_their_own_places_the_modulators_among_them
import Theorems.Thm_APFPaper1_where_every_bill_is_a_whole_number_a_family_that_can_be_held_has_a_cheapest_protocol_and_B05s_floor_of_one_holds
import Theorems.Thm_APFMark_inside_one_context_a_protocol_that_keeps_no_record_changes_no_side_a_drawing_inside_anothers_mark_turns_its_side_over_holding_takes_its_record_and_a_bare_nest_fails_B02s_second_sentence

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1. Every bill of the one world is a whole number. -/
theorem every_bill_of_the_one_world_is_a_whole_number (g : Ctx) (p : Pr g) :
    ∃ n : ℕ, ((calibration g (wholeRes g p) : NNReal) : ℝ) = n :=
  ⟨_, the_bill_is_the_number_of_records_kept g p⟩

/-- 2. B05's floor of one holds at every context of the one world. -/
theorem B05s_floor_holds_at_every_context_of_the_one_world (C : NNReal) (g : Ctx) :
    MarginalFloorAt C g :=
  ⟨one_pos, fun S D _ hSD hnov =>
    APFPaper1.Source.where_bills_are_whole_a_support_novel_distinction_raises_the_cost_by_at_least_one
      (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (every_bill_of_the_one_world_is_a_whole_number g) S D hSD.1 hnov⟩

/-- 3. The one world meets B05 as declared, every distinction tested and epsilon one. -/
theorem the_one_world_meets_B05 (C : NNReal) :
    APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
      wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) := fun g =>
  ⟨one_pos, fun S D _ hS hSD hnov => (B05s_floor_holds_at_every_context_of_the_one_world C g).2 S D hS hSD hnov⟩

/-- 4. The one world meets all eight declared forms in every context. -/
theorem the_one_world_meets_all_eight_declared_forms_in_every_context (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    SevenHold C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
        wholeRes calibration maint suff uses (fun _ _ => True)
        (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) :=
  ⟨(the_one_world_meets_seven_forms_everywhere_and_B05_wherever_the_rows_keep_their_own_places C hC p0).1,
    the_one_world_meets_B05 C⟩

/-- 5. In the nested context the row that marks the first place alone keeps the second place's record
too: marking the first place's own cell turns the second side over. -/
theorem in_the_nested_context_the_row_of_the_first_place_keeps_the_second_places_record_too :
    (1 : Fin (APFMark.Inside.nested.dims.1 + 1)) ∈
      APFMark.Words.maint APFMark.Inside.nested
        (APFMark.Words.pOf APFMark.Inside.nested
          (APFMark.Inside.marksAt APFMark.Inside.nested {0})) := by
  rw [APFMark.Words.what_the_protocol_of_a_row_maintains]
  have hk : APFMark.Inside.kept APFMark.Inside.nested
      (APFMark.Inside.pOf APFMark.Inside.nested (APFMark.Inside.marksAt APFMark.Inside.nested {0})) =
        {0} :=
    APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places APFMark.Inside.nested {0}
  have h0 : (0 : Fin (APFMark.Inside.nested.dims.1 + 1)) ∈ APFMark.Inside.kept APFMark.Inside.nested
      (APFMark.Inside.pOf APFMark.Inside.nested (APFMark.Inside.marksAt APFMark.Inside.nested {0})) := by
    rw [hk]; exact Finset.mem_singleton_self _
  have h1 : (1 : Fin (APFMark.Inside.nested.dims.1 + 1)) ∉ APFMark.Inside.kept APFMark.Inside.nested
      (APFMark.Inside.pOf APFMark.Inside.nested (APFMark.Inside.marksAt APFMark.Inside.nested {0})) := by
    rw [hk]; decide
  refine ⟨((fun _ => LawsOfForm.Form.blank, fun _ => LawsOfForm.Form.blank) :
    APFMark.Inside.St APFMark.Inside.nested), ?_⟩
  rw [(APFMark.Inside.keeping_only_the_first_places_record_turns_both_sides_over _ h0 h1).2,
    APFMark.Inside.with_nothing_drawn_the_first_side_is_unmarked_and_the_second_is_marked.2]
  decide

/-- 6. So the nested context's rows do not keep their own places. -/
theorem the_nested_contexts_rows_do_not_keep_their_own_places :
    ¬ RowsKeepTheirOwn APFMark.Inside.nested := by
  intro h
  have hm := in_the_nested_context_the_row_of_the_first_place_keeps_the_second_places_record_too
  have e := h {0}
  have hm' : (1 : Fin (APFMark.Inside.nested.dims.1 + 1)) ∈
      keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag APFMark.Inside.nested
        (APFMark.Words.pOf APFMark.Inside.nested
          (APFMark.Inside.marksAt APFMark.Inside.nested {0})).val.2 := Finset.mem_coe.mp hm
  rw [e] at hm'
  exact absurd (Finset.mem_singleton.mp hm') (by decide)

/-- 7. B05's floor holds at the nested context all the same, at every context of the grid. -/
theorem B05s_floor_holds_at_the_nested_context (C : NNReal) (a : GCtx) :
    MarginalFloorAt C (a, APFMark.Inside.nested) :=
  B05s_floor_holds_at_every_context_of_the_one_world C (a, APFMark.Inside.nested)

end APFOne
