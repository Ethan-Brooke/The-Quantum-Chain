/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_the_one_world_meets_seven_of_the_eight_declared_forms_in_every_context_and_B05_wherever_the_rows_keep_their_own_places_the_modulators_among_them
title: The one world meets seven of the eight declared forms in every context, B01, B02, B03, B04, B06, B07a and B07b, and B05's floor at every context whose marks rows keep exactly their own places, the modulator's among them; there a family costs the number of records it needs
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 19:37 Pacific time: "Ok proceed". A direction. No ruling. The forms
 as Def_APFOne_TheEightDeclaredFormsOfTheOneWorld says them, after the tie world's EightHold.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld and its source data. Nothing
 is derived from the inputs. B06 is read off the proposed form of pass 220, whose fidelity is NOT
 CERTIFIED. B05 is NOT shown at a context where a marks row keeps more than its own places, and it is not
 shown to fail there.
statement: in words.
 1. A distinction's record reads it; a sufficient set holds it; the bill is the number of records kept.
 2. B02: each distinction is fixed by what can follow, is not constant, and is drawn by some protocol.
 3. B03: every distinction alone costs at least one record, so more than nought.
 4. At a context whose rows keep their own places, every family has a protocol that keeps exactly the
    records it needs, so a family costs the number of records it needs, and B05's floor holds.
 5. The modulator's rows keep their own places.
 6. Seven of the eight forms hold in every context; with B05 at every context of the modulator.
 7. Where each place's mark holds one cell off the list, the rows keep their own places.
 8. The context of two modulators is such a context.
 9. So B05's floor holds where the coupled step lives.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheEightDeclaredFormsOfTheOneWorld
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_its_occupant_carrying_a_tied_pairs_record_and_the_modulators_side
import Theorems.Thm_APFPaper6_the_world_with_the_tie_meets_the_eight_declared_forms
import Theorems.Thm_APFPaper1_familyCost_count

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1a. A distinction's record reads it. -/
theorem the_record_of_a_distinction_reads_it (g : Ctx) (D : Dist g) : Reads g (recOfD g D) D.val := by
  unfold recOfD
  split_ifs with h
  · exact Or.inl ⟨_, Classical.choose_spec h, rfl⟩
  · exact Or.inr ⟨_, Classical.choose_spec (D.property.resolve_left h), rfl⟩

/-- 1b. A sufficient set holds the record needed. -/
theorem a_sufficient_set_holds_the_record_needed (g : Ctx) (p : Pr g) (sigma : Set (Rec g))
    (D : Dist g) (h : suff g p sigma D) : (↑(fam g D) : Set (Rec g)) ⊆ sigma := by
  obtain ⟨r, hr, hR⟩ := h
  intro x hx
  have e : x = recOfD g D := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
  rw [e, a_distinction_has_one_record g (recOfD g D) r D.val (the_record_of_a_distinction_reads_it g D) hR]
  exact hr

theorem what_is_maintained_is_what_is_kept (g : Ctx) (p : Pr g) :
    maint g p = (↑(keptByFragments (Rec := Rec) keptFrag g p.val.2) : Set (Rec g)) := rfl

/-- 1c. The bill is the number of records kept. -/
theorem the_bill_is_the_number_of_records_kept (g : Ctx) (p : Pr g) :
    ((calibration g (wholeRes g p) : NNReal) : ℝ) =
      ((keptByFragments (Rec := Rec) keptFrag g p.val.2).card : ℝ) :=
  NNReal.coe_natCast _

theorem a_grid_reading_protocol_keeps (a : GCtx) (d : APFPaper6.TiedGrid.Dn) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag a
      (APFPaper6.TiedGrid.pRead a d).val.2 = {APFPaper6.TiedGrid.recOfDn a d} := by
  show APFPaper6.TiedGrid.kf (APFPaper6.TiedGrid.rdFr a d) ∪ ∅ = _
  rw [Finset.union_empty]
  cases d <;> rfl

/-- The protocol that draws a distinction alone. -/
theorem every_distinction_is_drawn_by_some_protocol (g : Ctx) (D : Dist g) :
    ∃ p : Pr g, recOfD g D ∈ maint g p := by
  rcases g with ⟨a, b⟩
  have hR := the_record_of_a_distinction_reads_it (a, b) D
  rcases hR with ⟨d, _, hr⟩ | ⟨i, _, hr⟩
  · refine ⟨⟨pairWord (APFPaper6.TiedGrid.pRead a d).val
        (APFMark.Words.pOf b (APFMark.Inside.marksAt b ∅)).val,
      ⟨_, (APFPaper6.TiedGrid.pRead a d).property, _, (APFMark.Words.pOf b _).property, rfl⟩⟩, ?_⟩
    rw [hr]
    show _ ∈ (↑(keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord _ _).2) : Set (Rec (a, b)))
    rw [Finset.mem_coe, what_a_paired_word_keeps, a_grid_reading_protocol_keeps]
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _))
  · refine ⟨⟨pairWord (APFPaper6.TiedGrid.pNone a).val
        (APFMark.Words.pOf b (APFMark.Inside.marksAt b {i})).val,
      ⟨_, (APFPaper6.TiedGrid.pNone a).property, _, (APFMark.Words.pOf b _).property, rfl⟩⟩, ?_⟩
    rw [hr]
    show _ ∈ (↑(keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord _ _).2) : Set (Rec (a, b)))
    rw [Finset.mem_coe, what_a_paired_word_keeps]
    refine Finset.mem_union_right _ (Finset.mem_map_of_mem _ ?_)
    have hm : i ∈ APFMark.Words.maint b (APFMark.Words.pOf b (APFMark.Inside.marksAt b {i})) := by
      rw [APFMark.Words.what_the_protocol_of_a_row_maintains]
      apply APFMark.Words.a_protocol_can_change_every_side_at_whose_own_cell_it_leaves_a_mark
      rw [APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places]
      exact Finset.mem_singleton_self i
    exact Finset.mem_coe.mp hm

/-- 2. B02: each distinction is fixed by what can follow, is not constant, and is drawn. -/
theorem the_one_world_meets_B02 (C : NNReal) (hC : 1 ≤ C) :
    APFB02.B02SourceMeaning (Context := Ctx) (X := St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := Rec)
      (InClass C) Delta maint suff uses := by
  intro g D
  refine ⟨fun x y h => each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g D x y h,
    ?_, ?_⟩
  · rcases g with ⟨a, b⟩
    obtain ⟨f, hf⟩ := D
    rcases hf with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨z, _⟩ := b.free (fun _ => false)
      refine ⟨(((fun _ => true), zeroField), z), (((fun _ => false), zeroField), z), ?_⟩
      show gridSide (a, b) d _ ≠ gridSide (a, b) d _
      rw [gridSide_eq, gridSide_eq]
      exact fun h => Bool.noConfusion h
    · obtain ⟨z1, h1⟩ := b.free (fun _ => true)
      obtain ⟨z2, h2⟩ := b.free (fun _ => false)
      refine ⟨(((fun _ => false), zeroField), z1), (((fun _ => false), zeroField), z2), ?_⟩
      show APFMark.Inside.sideAt b.dims b.content i z1 ≠ APFMark.Inside.sideAt b.dims b.content i z2
      rw [h1 i, h2 i]
      exact fun h => Bool.noConfusion h
  · obtain ⟨p, hp⟩ := every_distinction_is_drawn_by_some_protocol g D
    exact ⟨p, maint g p, fun _ h => h, ⟨recOfD g D, hp, the_record_of_a_distinction_reads_it g D⟩,
      trivial⟩

/-- 3. B03: every distinction alone costs at least one record. -/
theorem a_distinction_alone_costs_at_least_one_record (g : Ctx) (D : Dist g) : (1 : ℝ) ≤ fcost g {D} := by
  obtain ⟨p, hp⟩ := every_distinction_is_drawn_by_some_protocol g D
  have h := APFPaper1.Source.card_needed_le_familyCost (wholeRes g) (calibration g) (maint g) (suff g)
    (uses g) (fun p => keptByFragments (Rec := Rec) keptFrag g p.val.2) (fam g)
    (the_bill_is_the_number_of_records_kept g) (what_is_maintained_is_what_is_kept g)
    (a_sufficient_set_holds_the_record_needed g) {D}
    ⟨p, fun e he => by
      rw [Finset.mem_singleton.mp he]
      exact ⟨maint g p, fun _ h => h, ⟨recOfD g D, hp, the_record_of_a_distinction_reads_it g D⟩,
        trivial⟩⟩
  rw [Finset.singleton_biUnion] at h
  simpa [fam] using h

theorem the_one_world_meets_B03 :
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {f : St g → Bool // Delta g f})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := Res)
      (Record := Rec) wholeRes calibration maint suff uses :=
  fun g D => lt_of_lt_of_le one_pos (a_distinction_alone_costs_at_least_one_record g D)

open Classical in
/-- What one distinction needs, split by half. -/
theorem what_a_distinction_needs_split_by_half (a : GCtx) (b : MCtx) (D : Dist (a, b)) :
    fam (a, b) D =
      ((if h : ∃ d, D.val = gridSide (a, b) d then ({Classical.choose h} : Finset APFPaper6.TiedGrid.Dn)
          else ∅).image (APFPaper6.TiedGrid.recOfDn a)).map (inlE (a, b)) ∪
        (if h : ∃ d, D.val = gridSide (a, b) d then (∅ : Finset (Fin (b.dims.1 + 1)))
          else {Classical.choose (D.property.resolve_left h)}).map (inrE (a, b)) := by
  unfold fam recOfD
  split_ifs with h <;> simp [inlE, inrE]

open Classical in
/-- 4a. At a context whose rows keep their own places, every family has a protocol that keeps exactly
the records it needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (a : GCtx) (b : MCtx)
    (hrows : RowsKeepTheirOwn b) (S : Finset (Dist (a, b))) :
    ∃ p : Pr (a, b), keptByFragments (Rec := Rec) keptFrag (a, b) p.val.2 = S.biUnion (fam (a, b)) ∧
      ∀ D ∈ S, ∃ sigma : Set (Rec (a, b)), sigma ⊆ maint (a, b) p ∧ suff (a, b) p sigma D ∧
        uses (a, b) p D sigma := by
  let gpart : Dist (a, b) → Finset APFPaper6.TiedGrid.Dn := fun D =>
    if h : ∃ d, D.val = gridSide (a, b) d then {Classical.choose h} else ∅
  let mpart : Dist (a, b) → Finset (Fin (b.dims.1 + 1)) := fun D =>
    if h : ∃ d, D.val = gridSide (a, b) d then ∅ else {Classical.choose (D.property.resolve_left h)}
  let p : Pr (a, b) := ⟨pairWord (APFPaper6.TiedGrid.pOfList a (S.biUnion gpart).toList).val
      (APFMark.Words.pOf b (APFMark.Inside.marksAt b (S.biUnion mpart))).val,
    ⟨_, (APFPaper6.TiedGrid.pOfList a _).property, _, (APFMark.Words.pOf b _).property, rfl⟩⟩
  have hk : keptByFragments (Rec := Rec) keptFrag (a, b) p.val.2 = S.biUnion (fam (a, b)) := by
    show keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord _ _).2 = _
    rw [what_a_paired_word_keeps, hrows]
    have hg : keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag a
        (APFPaper6.TiedGrid.pOfList a (S.biUnion gpart).toList).val.2 =
        (S.biUnion gpart).image (APFPaper6.TiedGrid.recOfDn a) := by
      have h := APFPaper6.TiedGrid.what_a_reading_protocol_keeps a (S.biUnion gpart).toList
      rw [Finset.toList_toFinset] at h
      exact h
    rw [hg]
    ext r
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image, Finset.mem_biUnion,
      what_a_distinction_needs_split_by_half]
    constructor
    · rintro (⟨x, ⟨d, ⟨D, hD, hd⟩, rfl⟩, rfl⟩ | ⟨i, ⟨D, hD, hi⟩, rfl⟩)
      · exact ⟨D, hD, Or.inl ⟨_, ⟨d, hd, rfl⟩, rfl⟩⟩
      · exact ⟨D, hD, Or.inr ⟨i, hi, rfl⟩⟩
    · rintro ⟨D, hD, ⟨x, ⟨d, hd, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩⟩
      · exact Or.inl ⟨_, ⟨d, ⟨D, hD, hd⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨D, hD, hi⟩, rfl⟩
  refine ⟨p, hk, fun D hD => ⟨maint (a, b) p, fun _ h => h, ⟨recOfD (a, b) D, ?_,
    the_record_of_a_distinction_reads_it (a, b) D⟩, trivial⟩⟩
  show recOfD (a, b) D ∈ (↑(keptByFragments (Rec := Rec) keptFrag (a, b) p.val.2) : Set (Rec (a, b)))
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_singleton_self _⟩)

/-- 4b. There a family costs the number of records it needs. -/
theorem a_family_costs_the_number_of_records_it_needs (a : GCtx) (b : MCtx) (hrows : RowsKeepTheirOwn b)
    (S : Finset (Dist (a, b))) : fcost (a, b) S = ((S.biUnion (fam (a, b))).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes (a, b)) (calibration (a, b)) (maint (a, b))
    (suff (a, b)) (uses (a, b)) (fun p => keptByFragments (Rec := Rec) keptFrag (a, b) p.val.2)
    (fam (a, b)) (the_bill_is_the_number_of_records_kept (a, b)) (what_is_maintained_is_what_is_kept (a, b))
    (a_sufficient_set_holds_the_record_needed (a, b)) S
    (every_family_has_a_protocol_that_keeps_what_it_needs a b hrows S)

/-- 4c. B05's floor holds at every context whose rows keep their own places. -/
theorem B05s_floor_holds_wherever_the_rows_keep_their_own_places (C : NNReal) (a : GCtx) (b : MCtx)
    (hrows : RowsKeepTheirOwn b) : MarginalFloorAt C (a, b) := by
  refine ⟨one_pos, fun S D _ _ hnov => ?_⟩
  have hnot : recOfD (a, b) D ∉ S.biUnion (fam (a, b)) := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs a b hrows S
    refine h p hp ?_ ⟨maint (a, b) p, fun _ hr => hr,
      ⟨recOfD (a, b) D, ?_, the_record_of_a_distinction_reads_it (a, b) D⟩⟩
    · have hcS : APFPaper1.Source.familyCost (wholeRes (a, b)) (calibration (a, b)) (maint (a, b))
          (suff (a, b)) (uses (a, b)) S = ((S.biUnion (fam (a, b))).card : ℝ) :=
        a_family_costs_the_number_of_records_it_needs a b hrows S
      rw [hcS, the_bill_is_the_number_of_records_kept (a, b) p, hk]
      linarith
    · show recOfD (a, b) D ∈ (↑(keptByFragments (Rec := Rec) keptFrag (a, b) p.val.2) : Set (Rec (a, b)))
      rw [hk]
      exact Finset.mem_coe.mpr hmem
  have hc : ((insert D S).biUnion (fam (a, b))).card = (S.biUnion (fam (a, b))).card + 1 := by
    rw [Finset.biUnion_insert]
    show ({recOfD (a, b) D} ∪ S.biUnion (fam (a, b))).card = _
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
  rw [a_family_costs_the_number_of_records_it_needs a b hrows,
    a_family_costs_the_number_of_records_it_needs a b hrows, hc]
  push_cast
  linarith

/-- 5. The modulator's rows keep their own places. -/
theorem the_modulators_rows_keep_their_own_places : RowsKeepTheirOwn APFMark.Inside.modulator := by
  intro H
  rcases H.eq_empty_or_nonempty with h | ⟨e, he⟩
  · rw [h]
    exact Finset.coe_eq_empty.mp
      (APFMark.Words.the_protocol_of_no_place_maintains_nothing APFMark.Inside.modulator)
  · have hu : H = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      rw [Fin.eq_zero i, ← Fin.eq_zero e]
      exact he
    rw [hu]
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_coe.mp (APFMark.Words.the_protocol_of_the_modulators_place_maintains_its_record i)

/-- 6. Seven of the eight forms hold in every context; B05's floor holds at every context of the
modulator, and wherever the rows keep their own places. -/
theorem the_one_world_meets_seven_forms_everywhere_and_B05_wherever_the_rows_keep_their_own_places
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    SevenHold C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      (∀ g : Ctx, RowsKeepTheirOwn g.2 → MarginalFloorAt C g) ∧
      ∀ a : GCtx, MarginalFloorAt C (a, APFMark.Inside.modulator) := by
  have hdesc : ∀ (g : Ctx) (f : APFB01.PhysicalState (InClass C g) → Prop),
      APFB01.Descends (InClass C g) (fun x : St g => f (APFB01.physicalClass (InClass C g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, the_one_world_meets_B02 C hC,
    the_one_world_meets_B03, fun g => NNReal.coe_nonneg _, ?_, fun i => ⟨rfl, fun G _ => le_refl _⟩,
    fun i => ⟨_, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩⟩,
    fun g h => B05s_floor_holds_wherever_the_rows_keep_their_own_places C g.1 g.2 h,
    fun a => B05s_floor_holds_wherever_the_rows_keep_their_own_places C a _
      the_modulators_rows_keep_their_own_places⟩
  exact APFB06.the_proposed_form_gives_the_form_of_2026_09_14 _ _ _ _ _ _ _ _ _ _ _ _ _
    (APFB06.the_form_on_words_gives_the_form_for_sentences_1_to_9 _ _ _ _ _ _ _ _ _ _ _ _ _
      (APFB06.the_bill_on_processes_gives_the_form_on_words _ _ _ _ _ _ _ _ _ _ _ _ _
        (the_one_world_meets_the_proposed_form_with_the_bill_said_of_processes C hC p0)))

/-- 7. Where each place's mark holds one cell off the list, the rows keep their own places. -/
theorem rows_keep_their_own_places_where_each_mark_holds_one_cell_off_the_list (b : MCtx)
    (hb : ∀ i : Fin (b.dims.1 + 1), ∃ j : Fin (b.dims.2 + 1),
      b.content i = LawsOfForm.Expr.cross (LawsOfForm.Expr.var (b.dims.1 + 1 + j.val))) :
    RowsKeepTheirOwn b := by
  intro H
  ext i
  have hm : i ∈ APFMark.Words.maint b (APFMark.Words.pOf b (APFMark.Inside.marksAt b H)) ↔
      i ∈ keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag b
        (APFMark.Words.pOf b (APFMark.Inside.marksAt b H)).val.2 := Finset.mem_coe
  rw [← hm, APFMark.Words.what_the_protocol_of_a_row_maintains]
  constructor
  · rintro ⟨z, hz⟩
    by_contra hi
    obtain ⟨j, hc⟩ := hb i
    have hk : i ∉ APFMark.Inside.kept b (APFMark.Inside.pOf b (APFMark.Inside.marksAt b H)) := by
      rw [APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places]
      exact hi
    exact hz (APFMark.Inside.a_protocol_that_does_not_keep_a_places_record_leaves_the_side_of_its_mark
      b i j hc _ hk z)
  · intro hi
    apply APFMark.Words.a_protocol_can_change_every_side_at_whose_own_cell_it_leaves_a_mark
    rw [APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places]
    exact hi

/-- 8. The context of two modulators, where the coupled step lives, has rows that keep their own
places. -/
theorem the_two_modulators_rows_keep_their_own_places : RowsKeepTheirOwn APFMark.Inside.twoModulators := by
  apply rows_keep_their_own_places_where_each_mark_holds_one_cell_off_the_list
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨9, rfl⟩

/-- 9. So B05's floor holds where the coupled step lives, at every context of the grid. -/
theorem B05s_floor_holds_where_the_coupled_step_lives (C : NNReal) (a : GCtx) :
    MarginalFloorAt C (a, APFMark.Inside.twoModulators) :=
  B05s_floor_holds_wherever_the_rows_keep_their_own_places C a _
    the_two_modulators_rows_keep_their_own_places

end APFOne
