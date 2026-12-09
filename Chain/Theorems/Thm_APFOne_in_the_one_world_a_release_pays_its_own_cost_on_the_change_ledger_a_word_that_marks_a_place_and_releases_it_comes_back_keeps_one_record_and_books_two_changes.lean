/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_in_the_one_world_a_release_pays_its_own_cost_on_the_change_ledger_a_word_that_marks_a_place_and_releases_it_comes_back_keeps_one_record_and_books_two_changes
title: In the one world the records a word keeps, once each, are never more than the changes it books; a word of one fragment books the same on both; and the word that marks the modulator's place and releases it comes back where it began, keeps one record and books two changes, so the release pays its own cost
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The ruling of 18:32 the same day, as the definition file quotes it.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld and the SUPPLIED change
 ledger of Def_APFOne_TheChangeLedgerOfTheOneWorldAndAWordThatMarksAPlaceAndReleasesIt. Nothing is derived
 from the inputs. A copy beyond reach is not typed in the one world: it has no interface beyond reach.
statement: in words.
 1. The records a word keeps, once each, are never more than the changes it books.
 2. A word of one fragment books the same on both ledgers.
 3. The wire that marks the modulator's place keeps that place's record; so does the wire that clears it.
 4. So the word that marks the place and then releases it keeps one record and books two changes.
 5. From every state where the place's own cell is empty, that word comes back to the state it began at.
 6. So it can follow every such state, on the one world's own bill, whatever the grid's capacity.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheChangeLedgerOfTheOneWorldAndAWordThatMarksAPlaceAndReleasesIt
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1. The records a word keeps, once each, are never more than the changes it books. -/
theorem the_holding_bill_is_never_more_than_the_change_bill (g0 : Ctx) {h k : Ctx} (w : Word Fr h k) :
    (keptByFragments (Rec := Rec) keptFrag g0 w).card ≤ changeCount g0 w := by
  induction w with
  | nil g => simp [keptByFragments, changeCount]
  | cons f w ih =>
    simp only [keptByFragments, changeCount]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)

/-- 2. A word of one fragment books the same on both ledgers. -/
theorem a_word_of_one_fragment_books_the_same_on_both_ledgers (g0 : Ctx) {h k : Ctx} (f : Fr h k) :
    (keptByFragments (Rec := Rec) keptFrag g0 (Word.cons f (Word.nil k))).card =
      changeCount g0 (Word.cons f (Word.nil k)) := by
  simp [keptByFragments, changeCount]

/-- 3a. The wire that marks the modulator's place keeps that place's record. -/
theorem the_wire_that_marks_the_modulators_place_keeps_its_record :
    APFMark.Words.keptFrag APFMark.Inside.modulator APFMark.Inside.modulator APFMark.Inside.modulator
        (APFMark.Words.Fr.wire APFMark.Inside.modulator
          (APFMark.Inside.prWire APFMark.Inside.modulator.dims
            (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ))) = {0} := by
  ext i
  have hi : i = 0 := @Subsingleton.elim _ (show Subsingleton (Fin 1) from inferInstance) i 0
  subst hi
  simp only [Finset.mem_singleton, iff_true]
  rw [APFMark.Words.what_a_wire_keeps]
  refine ⟨((fun _ => LawsOfForm.Form.blank, fun _ => LawsOfForm.marked) :
    APFMark.Inside.St APFMark.Inside.modulator), ?_⟩
  decide

/-- 3b. The wire that clears the modulator's place keeps that place's record too. -/
theorem the_wire_that_clears_the_modulators_place_keeps_its_record :
    APFMark.Words.keptFrag APFMark.Inside.modulator APFMark.Inside.modulator APFMark.Inside.modulator
        (APFMark.Words.Fr.wire APFMark.Inside.modulator (clearAll APFMark.Inside.modulator.dims)) =
      {0} := by
  ext i
  have hi : i = 0 := @Subsingleton.elim _ (show Subsingleton (Fin 1) from inferInstance) i 0
  subst hi
  simp only [Finset.mem_singleton, iff_true]
  rw [APFMark.Words.what_a_wire_keeps]
  refine ⟨((fun _ => LawsOfForm.marked, fun _ => LawsOfForm.marked) :
    APFMark.Inside.St APFMark.Inside.modulator), ?_⟩
  decide

/-- 4a. The word that marks the place and releases it keeps one record. -/
theorem the_word_that_marks_and_releases_keeps_one_record (a : GCtx) :
    keptByFragments (Rec := Rec) keptFrag (a, APFMark.Inside.modulator) (markThenRelease a) =
      {Sum.inr 0} := by
  simp only [markThenRelease, keptByFragments, keptFrag,
    the_wire_that_marks_the_modulators_place_keeps_its_record,
    the_wire_that_clears_the_modulators_place_keeps_its_record, Finset.map_singleton,
    Finset.union_empty, Finset.union_self]
  rfl

/-- 4b. It books two changes. -/
theorem the_word_that_marks_and_releases_books_two_changes (a : GCtx) :
    changeCount (a, APFMark.Inside.modulator) (markThenRelease a) = 2 := by
  simp only [markThenRelease, changeCount, keptFrag,
    the_wire_that_marks_the_modulators_place_keeps_its_record,
    the_wire_that_clears_the_modulators_place_keeps_its_record, Finset.card_map, Finset.card_singleton]

/-- Marking the place and clearing it gives back a state whose place's own cell was empty. -/
theorem marking_and_clearing_gives_back_a_state_with_an_empty_cell
    (z : APFMark.Inside.St APFMark.Inside.modulator) (hz : z.1 0 = LawsOfForm.Form.blank) :
    APFMark.Inside.runWire APFMark.Inside.modulator.dims (clearAll APFMark.Inside.modulator.dims)
        (APFMark.Inside.runWire APFMark.Inside.modulator.dims
          (APFMark.Inside.prWire APFMark.Inside.modulator.dims
            (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)) z) = z := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hi : i = 0 := @Subsingleton.elim _ (show Subsingleton (Fin 1) from inferInstance) i 0
    subst hi
    show LawsOfForm.Form.blank = z.1 0
    exact hz.symm
  · have hj : j.val < 9 := j.isLt
    show APFMark.Inside.drawCell (0, 8) (APFMark.Inside.runWire (0, 8)
        (APFMark.Inside.prWire (0, 8) (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)) z)
        (LawsOfForm.Expr.var (0 + 1 + j.val)) = z.2 j
    simp [APFMark.Inside.drawCell, APFMark.Inside.runWire, APFMark.Inside.prWire, hj]
    rfl

/-- 5. From every state where the place's own cell is empty, the word comes back to that state. -/
theorem the_word_that_marks_and_releases_comes_back (a : GCtx) (x : St (a, APFMark.Inside.modulator))
    (hx : x.2.1 0 = LawsOfForm.Form.blank) : Executes step (markThenRelease a) x x := by
  refine ⟨(x.1, APFMark.Inside.runWire APFMark.Inside.modulator.dims
      (APFMark.Inside.prWire APFMark.Inside.modulator.dims
        (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)) x.2), ⟨trivial, rfl⟩, ?_⟩
  refine ⟨x, ⟨trivial, ?_⟩, rfl⟩
  show x = (x.1, APFMark.Inside.runWire APFMark.Inside.modulator.dims
    (clearAll APFMark.Inside.modulator.dims)
    (APFMark.Inside.runWire APFMark.Inside.modulator.dims
      (APFMark.Inside.prWire APFMark.Inside.modulator.dims
        (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)) x.2))
  rw [marking_and_clearing_gives_back_a_state_with_an_empty_cell x.2 hx]

/-- 6. So it can follow every such state, on the one world's own bill, whatever the grid's capacity. -/
theorem the_word_that_marks_and_releases_can_follow_every_state_with_an_empty_cell (C : NNReal) (a : GCtx)
    (x : St (a, APFMark.Inside.modulator)) (hx : x.2.1 0 = LawsOfForm.Form.blank) :
    InClass C (a, APFMark.Inside.modulator) x ⟨(a, APFMark.Inside.modulator), markThenRelease a⟩ := by
  refine ⟨⟨x, the_word_that_marks_and_releases_comes_back a x hx⟩, ?_⟩
  show (((keptByFragments (Rec := Rec) keptFrag (a, APFMark.Inside.modulator)
      (markThenRelease a)).card : ℕ) : NNReal) ≤ C + APFMark.Words.cap APFMark.Inside.modulator
  rw [the_word_that_marks_and_releases_keeps_one_record, Finset.card_singleton]
  have hcap : APFMark.Words.cap APFMark.Inside.modulator = 1 := by
    show ((APFMark.Inside.modulator.dims.1 + 1 : ℕ) : NNReal) = 1
    norm_num [APFMark.Inside.modulator]
  rw [hcap]
  simp

end APFOne
