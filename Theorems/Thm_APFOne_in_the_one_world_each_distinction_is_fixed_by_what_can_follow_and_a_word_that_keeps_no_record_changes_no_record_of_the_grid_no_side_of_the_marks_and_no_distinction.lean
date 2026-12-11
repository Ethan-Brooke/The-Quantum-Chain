/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_in_the_one_world_each_distinction_is_fixed_by_what_can_follow_and_a_word_that_keeps_no_record_changes_no_record_of_the_grid_no_side_of_the_marks_and_no_distinction
title: In the one world each distinction is fixed by what can follow, a marks word follows there exactly when it follows in the marks, and a word that keeps no record changes no record of the grid, no side of the marks and no distinction
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 19:11 Pacific time: "Excellent - proceed. Let’s take time along the
 way to identify more cross ties between the worlds that we can use to make it more robust". A direction.
 No ruling.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld, with the distinctions of
 Def_APFOne_TheDistinctionsOfTheOneWorld. Nothing is derived from the inputs. Two clauses of the reduced
 B06 are shown here in the raw states; their passage to the physical states, and the rest of the form, are
 not done here.
statement: in words.
 1. A grid reading, as a word of one fragment, can follow a state of the one world exactly where its
    record is kept, where the grid's capacity is at least one.
 2. A marks word can follow a state of the one world exactly when it can follow the marks' half in the
    marks alone.
 3. So two states with the same class of what can follow have the same marks class.
 4. Each distinction of the one world is fixed by what can follow.
 5. A word of the one world that keeps no record changes no record of the grid and no side of the marks,
    and the marks' context does not change along it.
 6. So a closed word that keeps no record changes no distinction of its context.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheDistinctionsOfTheOneWorld
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step
import Theorems.Thm_APFPaper6_the_world_with_the_tie_meets_the_reduced_B06_with_the_bill_said_of_processes
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFOne

/-- 1. A grid reading can follow exactly where its record is kept. -/
theorem a_grid_reading_can_follow_in_the_one_world_exactly_where_its_record_is_kept (C : NNReal)
    (hC : 1 ≤ C) (a : GCtx) (b : MCtx) (d : APFPaper6.TiedGrid.Dn) (x : St (a, b)) :
    InClass C (a, b) x ⟨(a, b), Word.cons (Fr.grid b (APFPaper6.TiedGrid.rdFr a d)) (Word.nil _)⟩ ↔
      x.1.1 (APFPaper6.TiedGrid.recOfDn a d) = true := by
  have hruns : APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.rdFr a d) x.1 ↔
      x.1.1 (APFPaper6.TiedGrid.recOfDn a d) = true := by
    cases d <;> rfl
  have hkf : APFPaper6.TiedGrid.kf (APFPaper6.TiedGrid.rdFr a d) = {APFPaper6.TiedGrid.recOfDn a d} := by
    cases d <;> rfl
  constructor
  · rintro ⟨⟨_, _, ⟨h1, _⟩, _⟩, _⟩
    exact hruns.mp h1
  · intro h
    refine ⟨⟨_, _, ⟨hruns.mpr h, rfl⟩, rfl⟩, ?_⟩
    show (((keptFrag (a, b) _ _ (Fr.grid b (APFPaper6.TiedGrid.rdFr a d)) ∪ ∅).card : ℕ) : NNReal) ≤
      C + APFMark.Words.cap b
    simp only [Finset.union_empty, keptFrag, hkf, Finset.map_singleton, Finset.card_singleton,
      Nat.cast_one]
    exact le_trans hC (le_add_of_nonneg_right (by simp))

/-- 2. A marks word follows in the one world exactly when it follows in the marks. -/
theorem a_marks_word_can_follow_in_the_one_world_exactly_when_it_can_in_the_marks (C : NNReal)
    (a : GCtx) (b : MCtx) (x : St (a, b)) (w : WordFrom APFMark.Words.Fr b) :
    InClass C (a, b) x ⟨(a, w.1), liftMarks a w.2⟩ ↔ APFMark.Words.InClass b x.2 w := by
  constructor
  · rintro ⟨⟨z, hz⟩, _⟩
    obtain ⟨h1, _⟩ := (a_marks_word_runs_in_the_one_world_exactly_as_alone a w.2 x.1 x.2 z).mp hz
    exact (APFMark.Words.a_word_can_follow_exactly_when_it_runs b x.2 w).mpr ⟨z.2, h1⟩
  · intro h
    exact what_can_follow_in_the_marks_can_follow_in_the_one_world C a b x.1 x.2 w h

/-- 3. Two states with the same class of what can follow have the same marks class. -/
theorem the_same_class_in_the_one_world_gives_the_same_class_in_the_marks (C : NNReal) (a : GCtx)
    (b : MCtx) (x y : St (a, b)) (h : InClass C (a, b) x = InClass C (a, b) y) :
    APFMark.Words.InClass b x.2 = APFMark.Words.InClass b y.2 := by
  funext w
  apply propext
  rw [← a_marks_word_can_follow_in_the_one_world_exactly_when_it_can_in_the_marks C a b x w,
    ← a_marks_word_can_follow_in_the_one_world_exactly_when_it_can_in_the_marks C a b y w, h]

/-- 4. Each distinction of the one world is fixed by what can follow. -/
theorem each_distinction_of_the_one_world_is_fixed_by_what_can_follow (C : NNReal) (hC : 1 ≤ C)
    (g : Ctx) (D : Dist g) (x y : St g) (h : InClass C g x = InClass C g y) : D.val x = D.val y := by
  rcases g with ⟨a, b⟩
  obtain ⟨f, hf⟩ := D
  rcases hf with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · show APFPaper6.TiedGrid.readSide a d x.1 = APFPaper6.TiedGrid.readSide a d y.1
    rw [APFPaper6.TiedGrid.a_reading_is_of_its_record, APFPaper6.TiedGrid.a_reading_is_of_its_record]
    have e := congrFun h ⟨(a, b), Word.cons (Fr.grid b (APFPaper6.TiedGrid.rdFr a d)) (Word.nil _)⟩
    have hxy := (a_grid_reading_can_follow_in_the_one_world_exactly_where_its_record_is_kept C hC a b d
      x).symm.trans ((iff_of_eq e).trans
        (a_grid_reading_can_follow_in_the_one_world_exactly_where_its_record_is_kept C hC a b d y))
    exact Bool.eq_iff_iff.mpr hxy
  · have hm := the_same_class_in_the_one_world_gives_the_same_class_in_the_marks C a b x y h
    exact APFMark.Words.each_distinction_is_fixed_by_what_can_follow b
      ⟨APFMark.Inside.sideAt b.dims b.content i, ⟨i, rfl⟩⟩ x.2 y.2 hm

/-- 5. A word that keeps no record changes no record of the grid and no side of the marks, and the marks'
context does not change along it. -/
theorem a_word_that_keeps_no_record_changes_no_grid_record_and_no_marks_side (a0 : GCtx) (b0 : MCtx)
    {h k : Ctx} (W : Word Fr h k) :
    ∀ (x : St h) (y : St k), h.2 = b0 →
      keptByFragments (Rec := Rec) keptFrag (a0, b0) W = ∅ → Executes step W x y →
        y.1.1 = x.1.1 ∧ k.2 = h.2 ∧ APFMark.Words.sidesOf k.2 y.2 = APFMark.Words.sidesOf h.2 x.2 := by
  induction W with
  | nil g =>
      intro x y _ _ he
      have e : x = y := he
      subst e
      exact ⟨rfl, rfl, rfl⟩
  | cons f w ih =>
      intro x y hb hk he
      obtain ⟨z, ⟨_, hz⟩, hw⟩ := he
      have hk' := Finset.union_eq_empty.mp hk
      cases f with
      | grid b f0 =>
          obtain ⟨r1, r2, r3⟩ := ih z y hb hk'.2 hw
          have hkf : APFPaper6.TiedGrid.kf f0 = ∅ := Finset.map_eq_empty.mp hk'.1
          subst hz
          refine ⟨r1.trans ?_, r2, r3⟩
          cases f0 with
          | rd => exact absurd hkf (Finset.singleton_ne_empty _)
          | rdPair => exact absurd hkf (Finset.singleton_ne_empty _)
          | mk => exact absurd hkf (Finset.singleton_ne_empty _)
          | mkPair => exact absurd hkf (Finset.singleton_ne_empty _)
          | tick1 => rfl
          | tick2 => rfl
      | marks a f0 =>
          cases f0 with
          | wire w0 =>
              simp only at hb
              subst hb
              obtain ⟨r1, r2, r3⟩ := ih z y rfl hk'.2 hw
              have hkf := Finset.map_eq_empty.mp hk'.1
              subst hz
              exact ⟨r1, r2, r3.trans
                (APFMark.Words.a_wire_that_keeps_no_record_leaves_the_sides_as_they_are _ w0 hkf x.2)⟩
          | read i =>
              obtain ⟨r1, r2, r3⟩ := ih z y hb hk'.2 hw
              subst hz
              exact ⟨r1, r2, r3⟩
      | knockBoth a =>
          simp only at hb
          subst hb
          obtain ⟨r1, r2, r3⟩ := ih z y rfl hk'.2 hw
          have hkf := Finset.union_eq_empty.mp (Finset.map_eq_empty.mp hk'.1)
          subst hz
          refine ⟨r1, r2, r3.trans ?_⟩
          have e := APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two
          show APFMark.Words.sidesOf _ (APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2)) =
            APFMark.Words.sidesOf _ x.2
          rw [← (e _).1, ← (e _).2,
            APFMark.Words.a_wire_that_keeps_no_record_leaves_the_sides_as_they_are _ _ hkf.1,
            APFMark.Words.a_wire_that_keeps_no_record_leaves_the_sides_as_they_are _ _ hkf.2]

/-- 6. A closed word that keeps no record changes no distinction of its context. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world (g : Ctx)
    (W : Word Fr g g) (x y : St g) (hk : keptByFragments (Rec := Rec) keptFrag g W = ∅)
    (he : Executes step W x y) (f : St g → Bool) (hf : Delta g f) : f y = f x := by
  rcases g with ⟨a, b⟩
  obtain ⟨r1, _, r3⟩ := a_word_that_keeps_no_record_changes_no_grid_record_and_no_marks_side a b W x y
    rfl hk he
  rcases hf with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · show APFPaper6.TiedGrid.readSide a d y.1 = APFPaper6.TiedGrid.readSide a d x.1
    rw [APFPaper6.TiedGrid.a_reading_is_of_its_record, APFPaper6.TiedGrid.a_reading_is_of_its_record,
      r1]
  · have h := congrFun r3 i.val
    exact (dif_pos i.isLt).symm.trans (h.trans (dif_pos i.isLt))

end APFOne
