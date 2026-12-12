/-
APF Foundation Ledger — theorem node (Sib, atom pass 5, 2026-12-11; not gated, not reviewed)
name: APFSib_on_the_original_occupant_the_coupled_knock_keeps_the_two_cell_records_the_original_word_keeps_so_the_AT51_route_is_empty_and_the_drawn_cells_keep_every_reading
title: On the original occupant, the coupled knock keeps the two cell records the original word keeps; so the AT51
 route is empty there, and the drawn cells keep every reading the occupant carries
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 15:01 ("Tie it up"), read as his direction relayed by Auditor 088: tie the
 re-entry to the original admitted word and resolve ID1, ID2 and the scope of atom pass 2, keeping the full task and
 whole bill. Auditor 088's anchors: APFOne.the_coupled_step_can_follow_the_occupants_state and the coupled step's
 kept set ("resolve its exact kept set before calling it recordless"). Auditor 089: keep kept records indexed by the
 word. Built on the master's original occupant where the coupled step lives (gTwo, occTwo, heldTwo, alignTwo), the
 coupled step's exact kept set (APFMark.KeptOfTwo), the original word's marks part (APFOne.the_two_modulators_part_kept,
 as used by Seeker.Derivation.sameWord) and the coupled step's grid clause.
status: PROVED (standard axioms). Of the supplied original world; nothing is derived from the inputs.
statement: in words. At the original occupant's context gTwo (the grid's first context and the two modulators; each
 modulator's place is a mark drawn with one cell inside it).
 1. (The exact kept set.) The coupled knock keeps exactly the records of the two places of the marks, and none of the
    grid; in particular it keeps a record.
 2. (The original word's marks part.) The protocol of the row marked at every place, which is the marks part of the
    original word sameWord, keeps exactly the records of both places.
 3. (ID1, bound on the original word.) Every record the coupled knock keeps is a record the original word's marks
    part keeps.
 4. (The occupant carries both cells.) The occupant carries the side of each place, the distinction whose record is
    the record of that place's mark.
 5. (The scope fails; the AT51 route is empty here.) So the occupant keeps the record of the mark round each of its
    cells: AT51's antecedent is false for both, and the coupled knock keeps records, so AT49's antecedent is false
    for it too. Atom pass 2's route says nothing at the original occupant.
 6. (The original word draws both cells.) From any state of the marks, the original word's marks part leaves both
    places' own cells drawn.
 7. (A drawn cell stays drawn.) Each knock, and so the coupled knock, redraws the places' own cells as they are.
 8. (The drawn cells keep every reading.) At any state of the occupant's context with both own cells drawn, any
    number of coupled knocks leave all three readings the occupant carries as they were: the pair's distinction,
    because the coupled knock touches no grid record and changes no grid reading; and both sides, because a drawn
    cell stays drawn and holds its side.
note: What it does to atom pass 2 and to AT10. On the original occupant the route of atom pass 2 is empty: the
 occupant records the marks round its own cells (4, 2), so the scope fails, and the coupled knock keeps those very
 records (1), so B06's last sentence does not apply to it. ID1 holds there (3), but nothing follows from it on that
 route. What AT10 asks, that the records the occupant keeps are blind to the common knock, holds there anyway (8), by
 another route: the original word keeps both cell records by drawing both cells (6), every knock leaves them drawn
 (7), and the coupled step touches no grid record. These are facts of the supplied world, proved here with no input;
 they are what the basement's counted sentence "a kept record is a mark that stays drawn" (AT34) says should hold,
 realized on these wires, not derived from that sentence. The route does not use ID1, ID2 or the scope. On ID2: item 8
 is said of the coupled step's whole-state action, act (Fr.knockBoth (0, 0)), on all of St gTwo, not of a readout;
 the route does not need to call that action the re-entry of a cell mark, so ID2 is not used. What is not built here:
 the executed composite of the original word followed by coupled knocks, with its admission, its full carried task
 and its whole-prefix bill. Item 3 gives the kept-set inclusion such an account needs (the coupled knock adds no
 record beyond the word's marks part), and the single coupled step's admission at the occupant's state is already
 on the tree (APFOne.the_coupled_step_can_follow_the_occupants_state). An unchanged bill is not AT51 (Auditor 088),
 and is not claimed as it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFMark_in_the_context_of_two_each_places_feed_back_and_knock_keep_exactly_that_places_record_so_the_coupled_step_keeps_exactly_the_two_marks_records_and_none_of_the_grid
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_its_occupant_where_the_coupled_step_lives_and_the_coupled_step_can_follow_the_occupants_state
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step

set_option autoImplicit false

namespace APFSib.OriginalReEntry

open APFPaper1.Continuation APFPaper6.TurnRule3 LawsOfForm APFOne
open APFMark.Inside (twoModulators runWire knockFirst knockSecond feedBack firstRingWire secondRingWire firstCellIn
  secondCellIn sideAt prWire)

/-- **1. The exact kept set.** The coupled knock keeps exactly the records of the two places of the marks. -/
theorem the_coupled_knock_keeps_exactly_the_two_cell_records :
    keptFrag gTwo _ _ (Fr.knockBoth (0, 0)) =
      ({0, 1} : Finset (Fin (twoModulators.dims.1 + 1))).map (inrE gTwo) :=
  APFMark.KeptOfTwo.the_coupled_step_keeps_exactly_the_two_marks_records (0, 0)

/-- **1'. So it keeps a record:** the coupled knock is not recordless. -/
theorem the_coupled_knock_keeps_a_record : (inrE gTwo 0) ∈ keptFrag gTwo _ _ (Fr.knockBoth (0, 0)) := by
  rw [the_coupled_knock_keeps_exactly_the_two_cell_records]
  exact Finset.mem_map_of_mem _ (by simp)

/-- **2. The original word's marks part** (the protocol of the row marked at every place) keeps exactly the records of
both places. -/
theorem the_original_words_marks_part_keeps_both_places :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag twoModulators
        (APFMark.Words.pOf twoModulators (APFMark.Inside.marksAt twoModulators Finset.univ)).val.2 =
      Finset.univ :=
  the_two_modulators_part_kept Finset.univ

/-- **3. ID1, bound on the original word:** every record the coupled knock keeps is a record the original word's marks
part keeps. -/
theorem ID1_on_the_original_word :
    keptFrag gTwo _ _ (Fr.knockBoth (0, 0)) ⊆
      (keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag twoModulators
        (APFMark.Words.pOf twoModulators (APFMark.Inside.marksAt twoModulators Finset.univ)).val.2).map
        (inrE gTwo) := by
  rw [the_coupled_knock_keeps_exactly_the_two_cell_records, the_original_words_marks_part_keeps_both_places]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- **4. The occupant carries the side of each place.** -/
theorem the_occupant_carries_both_cells (p0 : V3) (i : Fin (twoModulators.dims.1 + 1)) :
    dMarksTwo i ∈ heldTwo p0 :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- **5. The scope fails, and the AT51 route is empty here:** the occupant keeps the record of each cell's mark (it
carries the side and its original word keeps the place's record), and the coupled knock keeps a record. -/
theorem the_scope_fails_and_the_coupled_knock_is_not_recordless (p0 : V3) :
    (∀ i : Fin (twoModulators.dims.1 + 1), dMarksTwo i ∈ heldTwo p0 ∧
      i ∈ keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag twoModulators
        (APFMark.Words.pOf twoModulators (APFMark.Inside.marksAt twoModulators Finset.univ)).val.2) ∧
    (keptFrag gTwo _ _ (Fr.knockBoth (0, 0))).Nonempty := by
  refine ⟨fun i => ⟨the_occupant_carries_both_cells p0 i, ?_⟩, ⟨_, the_coupled_knock_keeps_a_record⟩⟩
  rw [the_original_words_marks_part_keeps_both_places]
  exact Finset.mem_univ i

/-- **6. The original word's marks part draws both places' own cells,** from any state of the marks. -/
theorem the_original_word_draws_both_cells (z : APFMark.Listed.St twoModulators.dims)
    (i : Fin (twoModulators.dims.1 + 1)) :
    value ((runWire twoModulators.dims
      (prWire twoModulators.dims (APFMark.Inside.marksAt twoModulators Finset.univ)) z).1 i) = true := by
  simp [runWire, prWire, APFMark.Inside.marksAt, APFMark.Listed.marksAt, APFMark.Inside.drawCell, embed, marked,
    value]

/-- A wire that redraws every listed cell as it is leaves the listed cells as they are. -/
theorem a_wire_that_redraws_the_listed_cells_keeps_them (w : APFMark.Inside.Wire twoModulators.dims)
    (hw : w.1 = fun k => .var k.val) (z : APFMark.Listed.St twoModulators.dims) :
    (runWire twoModulators.dims w z).1 = z.1 := by
  funext i
  simp only [runWire, hw, APFMark.Inside.drawCell, i.isLt, dite_true]

/-- **7. A drawn cell stays drawn:** each knock redraws the places' own cells as they are. -/
theorem each_knock_keeps_the_own_cells (z : APFMark.Listed.St twoModulators.dims) :
    (knockFirst z).1 = z.1 ∧ (knockSecond z).1 = z.1 := by
  have hf : ∀ (w : APFMark.Inside.Wire twoModulators.dims), w.1 = (fun k => .var k.val) →
      ∀ n (y : APFMark.Listed.St twoModulators.dims), ((runWire twoModulators.dims w)^[n] y).1 = y.1 := by
    intro w hw n
    induction n with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', a_wire_that_redraws_the_listed_cells_keeps_them w hw, ih]
  constructor
  · exact (hf (firstRingWire firstCellIn) rfl 4 _).trans
      (a_wire_that_redraws_the_listed_cells_keeps_them (feedBack twoModulators 0 0) rfl z)
  · exact (hf (secondRingWire secondCellIn) rfl 4 _).trans
      (a_wire_that_redraws_the_listed_cells_keeps_them (feedBack twoModulators 1 9) rfl z)

/-- The coupled knock redraws the marks' own cells as they are. -/
theorem the_coupled_knock_keeps_the_own_cells (x : St gTwo) :
    (act (Fr.knockBoth (0, 0)) x).2.1 = x.2.1 := by
  show (knockFirst (knockSecond x.2)).1 = x.2.1
  rw [(each_knock_keeps_the_own_cells _).1, (each_knock_keeps_the_own_cells _).2]

/-- **8. The drawn cells keep every reading the occupant carries:** at a state with both own cells drawn, any number of
coupled knocks leave the pair's distinction and both sides as they were. -/
theorem the_drawn_cells_keep_every_reading_the_occupant_carries (p0 : V3) (x : St gTwo)
    (h0 : value (x.2.1 0) = true) (h1 : value (x.2.1 1) = true) (k : ℕ) :
    (dGridTwo p0).val ((act (Fr.knockBoth (0, 0)))^[k] x) = (dGridTwo p0).val x ∧
      ∀ i : Fin (twoModulators.dims.1 + 1),
        (dMarksTwo i).val ((act (Fr.knockBoth (0, 0)))^[k] x) = (dMarksTwo i).val x := by
  have hcells : ∀ n, ((act (Fr.knockBoth (0, 0)))^[n] x).2.1 = x.2.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', the_coupled_knock_keeps_the_own_cells, ih]
  have hgrid : ∀ n (c : GCtx) (d : APFPaper6.TiedGrid.Dn),
      APFPaper6.TiedGrid.readSide c d ((act (Fr.knockBoth (0, 0)))^[n] x).1 = APFPaper6.TiedGrid.readSide c d x.1 := by
    intro n
    induction n with
    | zero => intro c d; rfl
    | succ m ih =>
      intro c d
      rw [Function.iterate_succ_apply',
        (the_coupled_step_keeps_no_record_of_the_grid_and_changes_none gTwo (0, 0) _).2.2 c d, ih]
  have hside : ∀ (y : St gTwo) (i : Fin (twoModulators.dims.1 + 1)), y.2.1 = x.2.1 → (dMarksTwo i).val y = true := by
    intro y i hy
    show sideAt twoModulators.dims twoModulators.content i y.2 = true
    unfold sideAt
    rw [hy]
    fin_cases i
    · simp [h0]
    · simp only [Bool.or_eq_true]
      exact Or.inl h1
  refine ⟨hgrid k (0, 0) (Sum.inr (p0, false)), fun i => ?_⟩
  rw [hside _ i (hcells k), hside x i rfl]

end APFSib.OriginalReEntry
