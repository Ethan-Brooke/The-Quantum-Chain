/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_quarter_turn_one_world_meets_every_declared_form_in_every_context_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
title: Call 33 as amended, the headline. The quarter-turn one world meets every declared form in every context, B05's floor of one included; a way turned place by place by any count of quarter turns, with its links turned to match, carries every word of it; and at links of count nought it is the one world
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 07:48 Pacific: "Yes". The theorem file of pass 236 for the
 signed one world, whose proofs are carried here word for word to the quarter-turn one world; and, as there,
 the one world's proofs of the forms (passes 218 to 222), the renaming of B06's record sentences, and the two
 conversions of the proposed reduced B06 to the form of 2026-09-14. The quarter-turn one world's own theorems
 of this pass. Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld.
status: Every statement is about the SUPPLIED quarter-turn one world. Nothing is derived from the inputs.
 B06's form is CERTIFIED by the author's word of 2026-11-27 06:08 and not yet in the inputs file.
statement: in words.
 1. A grid reading can follow a state exactly where its record is kept.
 2. A word of the marks runs as in the one world, with the links forgotten, and leaves the grid half; so it
    can follow exactly when it can in the marks.
 3. Each distinction is fixed by what can follow.
 4. B02: each is fixed, not constant, and drawn.
 5. B03: each costs at least one record alone.
 6. B05: where every bill is a whole number, as here, a support novel distinction raises the cost by at
    least one.
 7. A word that keeps no record changes no grid record and no side of the marks; so a closed one changes no
    distinction and no physical distinction.
 8. The occupant's alignment carries a task exactly when it renames to one of the occupant's two; the
    occupant's protocol is in the joint class and can follow the occupant's state.
 9. The proposed reduced B06 with the bill said of processes, and so the form of 2026-09-14.
 10. Seven forms in every context: B01, B02, B03, B04, B06, B07a, B07b.
 11. The headline: the seven forms and B05's floor in every context; a turn carries every word; at links of
     count nought what can follow is the one world's.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld
import Theorems.Thm_APFOne_the_one_world_meets_all_eight_declared_forms_in_every_context_B05s_floor_holding_because_every_bill_is_a_whole_number_the_nested_context_among_them
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.Quarter

/-- 1. A grid reading can follow exactly where its record is kept. -/
theorem a_grid_reading_can_follow_in_the_quarter_turn_one_world_exactly_where_its_record_is_kept (C : NNReal)
    (hC : 1 ≤ C) (a : APFOne.GCtx) (b : APFOne.MCtx) (d : APFPaper6.TiedGrid.Dn) (x : StQ (a, b)) :
    InClassQO C (a, b) x
        ⟨(a, b), Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.rdFr a d)) (Word.nil _)⟩ ↔
      x.1.1.1 (APFPaper6.TiedGrid.recOfDn a d) = true := by
  refine Iff.trans ?_
    (APFOne.a_grid_reading_can_follow_in_the_one_world_exactly_where_its_record_is_kept C hC a b d (forgetQ x))
  unfold InClassQO APFOne.InClass Cont
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨z, y, ⟨h1, rfl⟩, rfl⟩; exact ⟨_, _, ⟨h1, rfl⟩, rfl⟩
  · rintro ⟨z, y, ⟨h1, rfl⟩, rfl⟩; exact ⟨_, _, ⟨h1, rfl⟩, rfl⟩

/-- 2. A word of the marks runs in the quarter-turn one world as in the one world, and leaves the grid half. -/
theorem a_marks_word_runs_in_the_quarter_turn_one_world_as_in_the_one_world (a : APFOne.GCtx) {b b' : APFOne.MCtx}
    (w : Word APFMark.Words.Fr b b') (x : StQ (a, b)) (z : StQ (a, b')) :
    Executes stepQO (APFOne.liftMarks a w) x z ↔
      Executes APFOne.step (APFOne.liftMarks a w) (forgetQ x) (forgetQ z) ∧ z.1 = x.1 := by
  induction w with
  | nil b =>
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have h1' : forgetQ x = forgetQ z := h1
      have h3 : x.2 = z.2 := by have h4 := congrArg Prod.snd h1'; exact h4
      exact Prod.ext h2.symm h3
  | cons f w ih =>
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      obtain ⟨h3, h4⟩ := (ih _ _).1 h2
      exact ⟨⟨_, ⟨h1, rfl⟩, h3⟩, h4⟩
    · rintro ⟨⟨y, ⟨h1, rfl⟩, h2⟩, h4⟩
      exact ⟨_, ⟨h1, rfl⟩, (ih _ _).2 ⟨h2, h4⟩⟩

theorem a_marks_word_can_follow_in_the_quarter_turn_one_world_exactly_when_it_can_in_the_marks (C : NNReal)
    (a : APFOne.GCtx) (b : APFOne.MCtx) (x : StQ (a, b)) (w : WordFrom APFMark.Words.Fr b) :
    InClassQO C (a, b) x ⟨(a, w.1), APFOne.liftMarks a w.2⟩ ↔ APFMark.Words.InClass b x.2 w := by
  refine Iff.trans ?_
    (APFOne.a_marks_word_can_follow_in_the_one_world_exactly_when_it_can_in_the_marks C a b (forgetQ x) w)
  unfold InClassQO APFOne.InClass Cont
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨forgetQ z, ((a_marks_word_runs_in_the_quarter_turn_one_world_as_in_the_one_world a w.2 x z).1 hz).1⟩
  · rintro ⟨⟨z1, z2⟩, hz⟩
    have h := (APFOne.a_marks_word_runs_in_the_one_world_exactly_as_alone a w.2 x.1.1 x.2 (z1, z2)).1 hz
    have hz1 : z1 = x.1.1 := h.2
    subst hz1
    exact ⟨(x.1, z2), (a_marks_word_runs_in_the_quarter_turn_one_world_as_in_the_one_world a w.2 x (x.1, z2)).2
      ⟨hz, rfl⟩⟩

theorem the_same_class_in_the_quarter_turn_one_world_gives_the_same_class_in_the_marks (C : NNReal)
    (a : APFOne.GCtx) (b : APFOne.MCtx) (x y : StQ (a, b)) (h : InClassQO C (a, b) x = InClassQO C (a, b) y) :
    APFMark.Words.InClass b x.2 = APFMark.Words.InClass b y.2 := by
  funext w
  apply propext
  rw [← a_marks_word_can_follow_in_the_quarter_turn_one_world_exactly_when_it_can_in_the_marks C a b x w,
    ← a_marks_word_can_follow_in_the_quarter_turn_one_world_exactly_when_it_can_in_the_marks C a b y w, h]

/-- 3. Each distinction of the quarter-turn one world is fixed by what can follow. -/
theorem each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow (C : NNReal) (hC : 1 ≤ C) :
    RespectsQ C := by
  intro g D x y h
  rcases g with ⟨a, b⟩
  obtain ⟨f, D1, rfl⟩ := D
  obtain ⟨f1, hf1⟩ := D1
  rcases hf1 with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · show APFPaper6.TiedGrid.readSide a d x.1.1 = APFPaper6.TiedGrid.readSide a d y.1.1
    rw [APFPaper6.TiedGrid.a_reading_is_of_its_record, APFPaper6.TiedGrid.a_reading_is_of_its_record]
    have e := congrFun h ⟨(a, b), Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.rdFr a d)) (Word.nil _)⟩
    have hxy := (a_grid_reading_can_follow_in_the_quarter_turn_one_world_exactly_where_its_record_is_kept C hC a b d
      x).symm.trans ((iff_of_eq e).trans
        (a_grid_reading_can_follow_in_the_quarter_turn_one_world_exactly_where_its_record_is_kept C hC a b d y))
    exact Bool.eq_iff_iff.mpr hxy
  · have hm := the_same_class_in_the_quarter_turn_one_world_gives_the_same_class_in_the_marks C a b x y h
    exact APFMark.Words.each_distinction_is_fixed_by_what_can_follow b
      ⟨APFMark.Inside.sideAt b.dims b.content i, ⟨i, rfl⟩⟩ x.2 y.2 hm

/-- 4. B02. -/
theorem the_quarter_turn_one_world_meets_B02 (C : NNReal) (hC : 1 ≤ C) :
    APFB02.B02SourceMeaning (Context := APFOne.Ctx) (X := StQ) (Q := fun g => WordFrom APFOne.Fr g)
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (Record := APFOne.Rec)
      (InClassQO C) DeltaQ APFOne.maint suffQ usesQ := by
  intro g D
  refine ⟨fun x y h => each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g D x y h,
    ?_, (APFOne.the_one_world_meets_B02 C hC g (renameQ g D)).2.2⟩
  obtain ⟨f, D1, rfl⟩ := D
  obtain ⟨x, y, hxy⟩ := (APFOne.the_one_world_meets_B02 C hC g D1).2.1
  exact ⟨evenQO x, evenQO y, hxy⟩

/-- 5. B03. -/
theorem a_quarter_turn_distinction_alone_costs_at_least_one_record (g : APFOne.Ctx) (D : DistQ g) :
    (1 : ℝ) ≤ APFPaper1.Source.familyCost (APFOne.wholeRes g) (APFOne.calibration g) (APFOne.maint g)
      (suffQ g) (usesQ g) {D} := by
  obtain ⟨p, hp⟩ := APFOne.every_distinction_is_drawn_by_some_protocol g (renameQ g D)
  have h := APFPaper1.Source.card_needed_le_familyCost (APFOne.wholeRes g) (APFOne.calibration g)
    (APFOne.maint g) (suffQ g) (usesQ g) (fun p => keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g p.val.2)
    (fun D => APFOne.fam g (renameQ g D))
    (APFOne.the_bill_is_the_number_of_records_kept g) (APFOne.what_is_maintained_is_what_is_kept g)
    (fun p s D => APFOne.a_sufficient_set_holds_the_record_needed g p s (renameQ g D)) {D}
    ⟨p, fun e he => by
      rw [Finset.mem_singleton.mp he]
      exact ⟨APFOne.maint g p, fun _ h => h, ⟨APFOne.recOfD g (renameQ g D), hp,
        APFOne.the_record_of_a_distinction_reads_it g (renameQ g D)⟩, trivial⟩⟩
  rw [Finset.singleton_biUnion] at h
  simpa [APFOne.fam] using h

theorem the_quarter_turn_one_world_meets_B03 :
    APFB03.B03TaskCost (Context := APFOne.Ctx) (D := fun g => {f : StQ g → Bool // DeltaQ g f})
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (R := APFOne.Res)
      (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ :=
  fun g D => lt_of_lt_of_le one_pos (a_quarter_turn_distinction_alone_costs_at_least_one_record g D)

/-- 6. B05. -/
theorem the_quarter_turn_one_world_meets_B05 (C : NNReal) :
    APFB05.MarginalFloor (Context := APFOne.Ctx) (D := DistQ) (P := APFOne.Pr) (R := APFOne.Res)
      (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ (fun _ _ => True)
      (fun g => ((APFOne.cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) := fun g =>
  ⟨one_pos, fun S D _ _ hSD hnov =>
    APFPaper1.Source.where_bills_are_whole_a_support_novel_distinction_raises_the_cost_by_at_least_one
      (APFOne.wholeRes g) (APFOne.calibration g) (APFOne.maint g) (suffQ g) (usesQ g)
      (APFOne.every_bill_of_the_one_world_is_a_whole_number g) S D hSD.1 hnov⟩

/-- 7. A word that keeps no record changes no grid record and no side of the marks. -/
theorem a_quarter_turn_word_that_keeps_no_record_changes_no_grid_record_and_no_marks_side (a0 : APFOne.GCtx)
    (b0 : APFOne.MCtx) {h k : APFOne.Ctx} (W : Word APFOne.Fr h k) :
    ∀ (x : StQ h) (y : StQ k), h.2 = b0 →
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag (a0, b0) W = ∅ → Executes stepQO W x y →
        y.1.1.1 = x.1.1.1 ∧ k.2 = h.2 ∧ APFMark.Words.sidesOf k.2 y.2 = APFMark.Words.sidesOf h.2 x.2 := by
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

theorem a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction (g : APFOne.Ctx)
    (W : Word APFOne.Fr g g) (x y : StQ g) (hk : keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g W = ∅)
    (he : Executes stepQO W x y) (f : StQ g → Bool) (hf : DeltaQ g f) : f y = f x := by
  rcases g with ⟨a, b⟩
  obtain ⟨r1, _, r3⟩ := a_quarter_turn_word_that_keeps_no_record_changes_no_grid_record_and_no_marks_side a b W x y
    rfl hk he
  obtain ⟨⟨f1, hf1⟩, rfl⟩ := hf
  rcases hf1 with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · show APFPaper6.TiedGrid.readSide a d y.1.1 = APFPaper6.TiedGrid.readSide a d x.1.1
    rw [APFPaper6.TiedGrid.a_reading_is_of_its_record, APFPaper6.TiedGrid.a_reading_is_of_its_record, r1]
  · have h := congrFun r3 i.val
    exact (dif_pos i.isLt).symm.trans (h.trans (dif_pos i.isLt))

theorem a_closed_quarter_turn_word_that_keeps_no_record_changes_no_physical_distinction (C : NNReal)
    (hr : RespectsQ C) (g : APFOne.Ctx) (W : Word APFOne.Fr g g) (x y : StQ g)
    (hk : keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g W = ∅) (hex : Executes stepQO W x y)
    (f : APFB01.PhysicalState (InClassQO C g) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClassQO C g) (DeltaQ g) (hr g)) :
    f (APFB01.physicalClass (InClassQO C g) y) = f (APFB01.physicalClass (InClassQO C g) x) := by
  obtain ⟨d, rfl⟩ := hf
  show d.val y = d.val x
  exact a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction g W x y hk hex d.val d.property

/-- 8. The occupant's alignment carries a task exactly when it renames to one of the occupant's two. -/
theorem a_task_is_carried_exactly_when_it_renames_to_one_of_the_occupants (C : NNReal) (hr : RespectsQ C)
    (p0 : V3) (t : APFB06.Task (InClassQO C APFOne.gOne)
      (APFB06.physicalDomain (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne))) :
    t ∈ (alignOneQ C hr p0).carried ↔
      ((APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne)).trans
        (renameQ APFOne.gOne)) t ∈ APFOne.heldOne p0 := by
  constructor
  · intro ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨D1, hD1, rfl⟩ := Finset.mem_map.mp hD
    simpa using hD1
  · intro ht
    refine Finset.mem_map.mpr ⟨APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne)
      (hr APFOne.gOne) t, Finset.mem_map.mpr ⟨_, ht, ?_⟩, ?_⟩
    · simp
    · simp

theorem the_occupants_protocol_is_in_the_quarter_turn_joint_class (C : NNReal) (hr : RespectsQ C) (p0 : V3) :
    APFOne.pKeepOne p0 ∈ APFB06.extensionalJoint (APFOne.maint APFOne.gOne)
      (fun p s t => suffQ APFOne.gOne p s
        (APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne) t))
      (fun p t s => usesQ APFOne.gOne p
        (APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne) t) s)
      (alignOneQ C hr p0).carried := by
  intro t ht
  exact (APFOne.the_occupants_protocol_draws_exactly_both p0).1 _
    ((a_task_is_carried_exactly_when_it_renames_to_one_of_the_occupants C hr p0 t).mp ht)

theorem the_occupants_protocol_can_follow_the_quarter_turn_occupants_state (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    InClassQO C APFOne.gOne (occQ p0) (APFOne.pKeepOne p0).val :=
  (at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds C APFOne.gOne (APFOne.occ p0)
    _).2 (APFOne.the_occupants_protocol_can_follow_the_occupants_state C hC p0)

/-- 9. The proposed reduced B06 with the bill said of processes. -/
theorem the_quarter_turn_one_world_meets_the_proposed_form_with_the_bill_said_of_processes (C : NNReal)
    (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := APFOne.Rec) stepQO APFOne.resource
      APFOne.calibration (APFOne.cap C)
      (fun g => APFB06.physicalDomain (InClassQO C g) (DeltaQ g)
        (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g))
      APFOne.protocols
      (fun g => APFB06.extensionalJoint (APFOne.maint g)
        (fun p s t => suffQ g p s
          (APFB06.taskEquiv (InClassQO C g) (DeltaQ g)
            (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => usesQ g p
          (APFB06.taskEquiv (InClassQO C g) (DeltaQ g)
            (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      (actualJointQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0)
      APFOne.keptFrag
      (fun g p s t => suffQ g p s
        (APFB06.taskEquiv (InClassQO C g) (DeltaQ g)
          (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => usesQ g p
        (APFB06.taskEquiv (InClassQO C g) (DeltaQ g)
          (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hr := each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC
  refine ⟨⟨⟨APFOne.gOne, alignOneQ C hr p0⟩, Set.mem_singleton _, ?_, ?_, APFOne.pKeepOne p0,
    the_occupants_protocol_is_in_the_quarter_turn_joint_class C hr p0,
    ⟨occQ p0, the_occupants_protocol_can_follow_the_quarter_turn_occupants_state C hC p0⟩, ?_, ?_⟩,
    fun g => ⟨?_, ?_, one_pos, APFOne.every_word_of_the_one_world_bills_one_unit_a_record g,
      APFOne.pNoneOne g, ?_⟩,
    fun g W x y hk hex f hf =>
      a_closed_quarter_turn_word_that_keeps_no_record_changes_no_physical_distinction C hr g W x y hk hex f hf⟩
  · exact Finset.map_nonempty.mpr (Finset.map_nonempty.mpr (Finset.insert_nonempty _ _))
  · refine le_trans (sInf_le ⟨APFOne.pKeepOne p0, the_occupants_protocol_is_in_the_quarter_turn_joint_class C hr p0,
      rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr (APFOne.the_occupants_protocol_bills_no_more_than_the_capacity C hC p0)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      ((APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne)).trans
        (renameQ APFOne.gOne))
      (APFOne.maint APFOne.gOne) (APFOne.suff APFOne.gOne) (APFOne.uses APFOne.gOne)
      (fun _ : APFOne.Dist APFOne.gOne => True) (APFOne.pKeepOne p0) _ (APFOne.heldOne p0)
      (a_task_is_carried_exactly_when_it_renames_to_one_of_the_occupants C hr p0)
      (APFOne.the_occupants_protocol_draws_exactly_both p0)
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      ((APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne)).trans
        (renameQ APFOne.gOne))
      (APFOne.maint APFOne.gOne) (APFOne.suff APFOne.gOne) (APFOne.uses APFOne.gOne)
      (fun _ : APFOne.Dist APFOne.gOne => True) _ (APFOne.heldOne p0)
      (a_task_is_carried_exactly_when_it_renames_to_one_of_the_occupants C hr p0)
      (APFOne.every_part_of_the_occupants_two_is_drawn_alone p0)
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      ((APFB06.taskEquiv (InClassQO C g) (DeltaQ g) (hr g)).trans (renameQ g))
      (APFOne.maint g) (APFOne.suff g) (APFOne.uses g) (APFOne.one_record_each_in_the_one_world g)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      ((APFB06.taskEquiv (InClassQO C g) (DeltaQ g) (hr g)).trans (renameQ g))
      (APFOne.maint g) (APFOne.suff g) (APFOne.uses g) (fun _ : APFOne.Dist g => True)
      (APFOne.every_record_kept_in_the_one_world_is_drawn g)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      ((APFB06.taskEquiv (InClassQO C g) (DeltaQ g) (hr g)).trans (renameQ g))
      (APFOne.maint g) (APFOne.suff g) (APFOne.uses g) (fun _ : APFOne.Dist g => True)
      (APFOne.pNoneOne g) ∅ ∅
      (fun t => ⟨fun ht => absurd ht (Finset.notMem_empty t),
        fun ht => absurd ht (Finset.notMem_empty _)⟩)
      (APFOne.the_protocol_of_nothing_draws_exactly_nothing g)

/-- 10. Seven forms in every context. -/
theorem the_quarter_turn_one_world_meets_seven_forms_in_every_context (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    SevenHoldQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0 := by
  have hdesc : ∀ (g : APFOne.Ctx) (f : APFB01.PhysicalState (InClassQO C g) → Prop),
      APFB01.Descends (InClassQO C g) (fun x : StQ g => f (APFB01.physicalClass (InClassQO C g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, the_quarter_turn_one_world_meets_B02 C hC,
    the_quarter_turn_one_world_meets_B03, fun g => NNReal.coe_nonneg _, ?_, fun i => ⟨rfl, fun G _ => le_refl _⟩,
    fun i => ⟨_, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩⟩
  exact APFB06.the_proposed_form_gives_the_form_of_2026_09_14 _ _ _ _ _ _ _ _ _ _ _ _ _
    (APFB06.the_form_on_words_gives_the_form_for_sentences_1_to_9 _ _ _ _ _ _ _ _ _ _ _ _ _
      (APFB06.the_bill_on_processes_gives_the_form_on_words _ _ _ _ _ _ _ _ _ _ _ _ _
        (the_quarter_turn_one_world_meets_the_proposed_form_with_the_bill_said_of_processes C hC p0)))

/-- 11. The headline. -/
theorem the_quarter_turn_one_world_meets_every_declared_form_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    SevenHoldQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := APFOne.Ctx) (D := DistQ) (P := APFOne.Pr) (R := APFOne.Res)
        (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ
        (fun _ _ => True) (fun g => ((APFOne.cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
      (∀ (w : Bool) (n : V3 → ZMod 4) (g : APFOne.Ctx) (x : StQ g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (gaugeQO w n x) W ↔ InClassQO C g x W) ∧
      (∀ (g : APFOne.Ctx) (x : APFOne.St g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (evenQO x) W ↔ APFOne.InClass C g x W) :=
  ⟨the_quarter_turn_one_world_meets_seven_forms_in_every_context C hC p0, the_quarter_turn_one_world_meets_B05 C,
    fun w n g x W => what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn C w n g x W,
    fun g x W => at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds C g x W⟩

end APFOne.Quarter
