import InstalledBoundary

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.RemoteRepair

namespace APFOne.ReturnTest

/-- With a fixed grid preparation every original word acts only on the values of
the marks' cells, including its coupled fragments. -/
def agrees {g : Ctx} (x y : St g) : Prop :=
  x.1 = y.1 ∧ (∀ i, value (x.2.1 i) = value (y.2.1 i)) ∧
    ∀ j, value (x.2.2 j) = value (y.2.2 j)

private theorem follows {g h : Ctx} (f : Fr g h) (x y : St g) (a : agrees x y) :
    (runs f x → runs f y) ∧ agrees (act f x) (act f y) := by
  obtain ⟨grid,ha,hb⟩ := a
  cases f with
  | grid b f =>
    refine ⟨?_,congrArg (APFPaper6.TiedGrid.act f) grid,ha,hb⟩
    change APFPaper6.TiedGrid.runs f x.1 → APFPaper6.TiedGrid.runs f y.1
    rw [grid]
    exact id
  | marks a f =>
    cases f with
    | read i => exact ⟨fun hx => (ha i).symm.trans hx,grid,ha,hb⟩
    | wire w =>
      exact ⟨fun _ => trivial,grid,APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree _ w _ _ ha hb⟩
  | knockBoth a =>
    have second := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockSecondWire _ _ ha hb
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two y.2).2] at second
    have first := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockFirstWire _ _ second.1 second.2
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1] at first
    exact ⟨fun _ => trivial,congrArg (fun z : APFPaper6.TiedGrid.St => (z.1,turnField z.2)) grid,first⟩

private theorem transfers {g h : Ctx} (w : Word Fr g h) (x y : St g) (z : St h)
    (a : agrees x y) (run : Executes step w x z) : ∃ v, Executes step w y v := by
  induction w with
  | nil => exact ⟨y,rfl⟩
  | cons f w ih =>
    obtain ⟨m,⟨hr,rfl⟩,tail⟩ := run
    obtain ⟨v,hv⟩ := ih (act f x) (act f y) z (follows f x y a).2 tail
    exact ⟨v,act f y,⟨(follows f x y a).1 hr,rfl⟩,hv⟩

theorem agree_gives_same_profile {g : Ctx} (C : NNReal) (x y : St g) (a : agrees x y) :
    InClass C g x = InClass C g y := by
  have b : agrees y x := ⟨a.1.symm,fun i => (a.2.1 i).symm,fun j => (a.2.2 j).symm⟩
  funext w
  apply propext
  exact ⟨fun ⟨⟨z,r⟩,bill⟩ => ⟨transfers w.2 _ _ _ a r,bill⟩,
    fun ⟨⟨z,r⟩,bill⟩ => ⟨transfers w.2 _ _ _ b r,bill⟩⟩

/-- Reflection of any marks-word observation into the original coupled-world profile. -/
theorem marks_test (C : NNReal) (g : Ctx) (x : St g) (w : WordFrom APFMark.Words.Fr g.2) :
    InClass C g x ⟨(g.1,w.1),liftMarks g.1 w.2⟩ ↔ APFMark.Words.InClass g.2 x.2 w := by
  constructor
  · rintro ⟨⟨z,run⟩,_⟩
    exact (APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr
      ⟨z.2,((a_marks_word_runs_in_the_one_world_exactly_as_alone _ w.2 _ _ z).mp run).1⟩
  · exact what_can_follow_in_the_marks_can_follow_in_the_one_world C _ _ _ _ w

theorem same_profile_reads_all_cells {g : Ctx} (C : NNReal) (x y : St g)
    (same : InClass C g x = InClass C g y) :
    (∀ i, value (x.2.1 i) = value (y.2.1 i)) ∧
    ∀ j, value (x.2.2 j) = value (y.2.2 j) := by
  apply (APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell _ _ _).mp
  funext w
  exact propext ((marks_test C g x w).symm.trans ((iff_of_eq (congrFun same _)).trans (marks_test C g y w)))


private theorem finish_own (x : St gTwo) (i : Fin (twoModulators.dims.1 + 1)) :
    value ((ServingMotion.finish x).2.1 i) = true := by
  change value (drawCell twoModulators.dims x.2
    (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  have markedHere (j : Fin (twoModulators.dims.1+1)) : marksAt twoModulators Finset.univ j = marked := by
    simp [marksAt, APFMark.Listed.marksAt]
  rw [markedHere]
  rfl

private theorem finish_off (x : St gTwo) (j : Fin (twoModulators.dims.2 + 1)) :
    (ServingMotion.finish x).2.2 j = x.2.2 j :=
  a_cell_off_the_list_drawn_is_that_cell twoModulators.dims x.2 j

/-- Whether the full serving word itself returns to its starting carrier is decided
by the two own cells' values. The raw occupant constructor specifies the two SIDE readings. -/
theorem original_service_returns_iff (C : NNReal) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) :
    (∃ y, Executes step (pKeepTwo p).val.2 x y ∧ InClass C gTwo y = InClass C gTwo x) ↔
      ∀ i : Fin (twoModulators.dims.1 + 1), value (x.2.1 i) = true := by
  constructor
  · rintro ⟨y,run,back⟩
    obtain ⟨_,rfl⟩ := (ServingMotion.executes_iff p x y).mp run
    exact fun i => ((same_profile_reads_all_cells C _ _ back).1 i).symm.trans (finish_own x i)
  · intro own
    refine ⟨_,(ServingMotion.executes_iff p x _).mpr ⟨paid,rfl⟩,agree_gives_same_profile C _ _ ?_⟩
    exact ⟨rfl,fun i => (finish_own x i).trans (own i).symm,fun j => congrArg value (finish_off x j)⟩

/-- Cross one existing ring cell. Both listed sides depend only on own cells and cells
0 and 9 off-list. This fixed wire changes neither, on any input. -/
def ringWire : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => if j = 1 then .cross (.var (2 + j.val)) else .var (2 + j.val))

def ringFrag : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators ringWire)
def ringStep (x : St gTwo) := act ringFrag x

private theorem ring_own (x : St gTwo) (i : Fin (twoModulators.dims.1 + 1)) : (ringStep x).2.1 i = x.2.1 i :=
  a_listed_cell_drawn_is_that_cell twoModulators.dims x.2 i

private theorem ring_on (x : St gTwo) : (ringStep x).2.2 1 = Form.cross (x.2.2 1) := by
  rfl

private theorem ring_off (x : St gTwo) (j : Fin (twoModulators.dims.2 + 1)) (h : j ≠ 1) : (ringStep x).2.2 j = x.2.2 j := by
  change drawCell twoModulators.dims x.2 (if j = 1 then _ else .var (2 + j.val)) = _
  rw [if_neg h]
  exact a_cell_off_the_list_drawn_is_that_cell twoModulators.dims x.2 j

theorem ring_keeps_no_record : keptFrag gTwo gTwo gTwo ringFrag = ∅ := by
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators ringWire)).map _ = _
  suffices e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators ringWire) = ∅ by
    rw [e,Finset.map_empty]
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => ?_)
  obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ ringWire i).mp hi
  apply hz
  fin_cases i
  · rfl
  · rfl

/-- This fixed, state-independent word traverses two physically distinguishable states
and returns to the exact physical class. The hidden change is detectable by an original
marks word and keeps no ledger record at any input. -/
theorem ring_is_a_two_cycle (C : NNReal) (x : St gTwo) :
    Executes step (Word.single ringFrag) x (ringStep x) ∧
    InClass C gTwo (ringStep x) ≠ InClass C gTwo x ∧
    Executes step (Word.single ringFrag) (ringStep x) (ringStep (ringStep x)) ∧
    InClass C gTwo (ringStep (ringStep x)) = InClass C gTwo x := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,⟨_,⟨trivial,rfl⟩,rfl⟩,agree_gives_same_profile C _ _ ?_⟩
  · intro same
    have h := (same_profile_reads_all_cells C _ _ same).2 1
    rw [ring_on] at h
    cases he : value (x.2.2 1) <;> simp [value,he] at h
  · refine ⟨rfl,fun i => congrArg value ((ring_own _ i).trans (ring_own x i)),?_⟩
    intro j
    by_cases h : j = 1
    · subst j
      rw [ring_on,ring_on]
      simp [value]
    · exact congrArg value ((ring_off _ j h).trans (ring_off x j h))

/-- The precise complete original service runs after the periodic prefix at no
change to its original set of records. The whole history is admitted from the two-site
occupant and returns to its physical class at the cut immediately before service. -/
theorem two_site_return_and_full_service (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) :
    let x := target p q
    let w := Word.cons ringFrag (Word.cons ringFrag (pKeepTwo p).val.2)
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    InClass C gTwo (ringStep x) ≠ InClass C gTwo x ∧
    InClass C gTwo (ringStep (ringStep x)) = InClass C gTwo x ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 ∧
    ¬ RecordedArrival.paidArrival C p x := by
  dsimp only
  let x := target p q
  have bill : resource gTwo ⟨gTwo,Word.cons ringFrag (Word.cons ringFrag (pKeepTwo p).val.2)⟩ =
      resource gTwo (pKeepTwo p).val := by
    change keptFrag gTwo _ _ ringFrag ∪ (keptFrag gTwo _ _ ringFrag ∪ _) = _
    simp [ring_keeps_no_record]
    rfl
  obtain ⟨_,differentMid,_,sameEnd⟩ := ring_is_a_two_cycle C x
  refine ⟨⟨⟨ServingMotion.finish (ringStep (ringStep x)),_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,?_⟩,?_⟩,differentMid,sameEnd,bill,
    (congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p),RecordedArrival.two_site_does_not_arrive C hC p q different⟩
  · exact (ServingMotion.executes_iff p _ _).mpr ⟨decide_eq_true rfl,rfl⟩
  · exact (congrArg (calibration gTwo) bill).le.trans (ServingMotion.admitted_from_start C hC p Finset.univ).2

#print axioms original_service_returns_iff
#print axioms ring_is_a_two_cycle
#print axioms two_site_return_and_full_service


/-- One of the four original wires restoring the two own cell readings. No
grid data, off-list arrangement or pair-writing operation appears in the wire. -/
def restore (v : Fin (twoModulators.dims.1 + 1) → Bool) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators
    (fun i => embed (normal (v i)), fun j => .var (2 + j.val)))

private theorem restore_agrees (x : St gTwo) :
    agrees (act (restore (fun i => value (x.2.1 i))) (ServingMotion.finish x)) x := by
  refine ⟨rfl,?_,?_⟩
  · intro i
    change value (drawCell twoModulators.dims _ (embed (normal _))) = _
    rw [an_arrangement_written_as_an_expression_is_drawn_as_itself]
    change value (normal (value (x.2.1 i))) = value (x.2.1 i)
    cases value (x.2.1 i) <;> rfl
  · intro j
    exact congrArg value ((a_cell_off_the_list_drawn_is_that_cell twoModulators.dims
      (ServingMotion.finish x).2 j).trans (finish_off x j))

def backAfterService (p : V3) (v : Fin (twoModulators.dims.1 + 1) → Bool) : Word Fr gTwo gTwo :=
  (pKeepTwo p).val.2.append (Word.single (restore v))

theorem service_returns_at_original_bill (C : NNReal) (hC : 1 ≤ C) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) :
    let v := fun i => value (x.2.1 i)
    let w := backAfterService p v
    let y := act (restore v) (ServingMotion.finish x)
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    Executes step w x y ∧ InClass C gTwo y = InClass C gTwo x ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    InClass C gTwo x ⟨gTwo,w⟩ := by
  dsimp only
  let v := fun i => value (x.2.1 i)
  have service := (ServingMotion.executes_iff p x (ServingMotion.finish x)).mpr ⟨paid,rfl⟩
  have back : Executes step (backAfterService p v) x (act (restore v) (ServingMotion.finish x)) :=
    (executes_append step _ _ _ _).mpr ⟨_,service,_,⟨trivial,rfl⟩,rfl⟩
  have join {a b : Ctx} (aWord : Word Fr a b) (bWord : Word Fr b gTwo) :
      keptByFragments (Rec := Rec) keptFrag gTwo (aWord.append bWord) =
      keptByFragments keptFrag gTwo aWord ∪ keptByFragments keptFrag gTwo bWord := by
    induction aWord with
    | nil => simp [Word.append,keptByFragments]
    | cons f tail ih => simp [Word.append,keptByFragments,ih,Finset.union_assoc]
  have bill : resource gTwo ⟨gTwo,backAfterService p v⟩ = resource gTwo (pKeepTwo p).val := by
    change keptByFragments (Rec := Rec) keptFrag gTwo ((pKeepTwo p).val.2.append _) = _
    rw [join]
    change resource gTwo (pKeepTwo p).val ∪
      ((APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators _)).map (inrE gTwo) ∪ ∅) = _
    rw [Finset.union_empty,ServingMotion.original_records]
    apply Finset.union_eq_left.mpr
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  refine ⟨service,back,agree_gives_same_profile C _ _ (restore_agrees x),bill,⟨⟨_,back⟩,?_⟩⟩
  exact (congrArg (calibration gTwo) bill).le.trans (ServingMotion.admitted_from_start C hC p Finset.univ).2

#print axioms service_returns_at_original_bill


/-- The feedback already defined by the two-modulator model for the first place. -/
def originalFeedback : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (feedBack twoModulators 0 0))
def feedbackStep (x : St gTwo) := act originalFeedback x

private theorem inner_toggles (x : St gTwo) :
    value ((feedbackStep x).2.2 0) = !(value (x.2.2 0)) :=
  the_feed_back_of_a_mark_turns_the_cell_inside_it_over twoModulators 0 0 rfl x.2

private theorem feedback_keeps_own (x : St gTwo) : (feedbackStep x).2.1 = x.2.1 :=
  the_feed_back_leaves_every_cell_of_a_place_as_drawn twoModulators 0 0 x.2

private theorem feedback_keeps_other (x : St gTwo) (j : Fin (twoModulators.dims.2+1)) (h : j ≠ 0) :
    (feedbackStep x).2.2 j = x.2.2 j :=
  the_feed_back_leaves_every_other_cell_off_the_list_as_drawn twoModulators 0 0 x.2 j h

/-- The original feedback gives a physically nonconstant cycle through the exact initial
carrier. Its history can immediately serve the unchanged full task. -/
theorem feedback_return (C : NNReal) (x : St gTwo) :
    InClass C gTwo (feedbackStep x) ≠ InClass C gTwo x ∧
    InClass C gTwo (feedbackStep (feedbackStep x)) = InClass C gTwo x := by
  constructor
  · intro same
    have h := (same_profile_reads_all_cells C _ _ same).2 0
    rw [inner_toggles] at h
    cases he : value (x.2.2 0) <;> simp [he] at h
  · apply agree_gives_same_profile
    refine ⟨rfl,?_,?_⟩
    · intro i
      rw [feedback_keeps_own,feedback_keeps_own]
    · intro j
      by_cases h : j = 0
      · subst j
        rw [inner_toggles,inner_toggles,Bool.not_not]
      · rw [feedback_keeps_other _ _ h,feedback_keeps_other _ _ h]

private theorem feedback_bill_subset (p : V3) :
    keptFrag gTwo _ _ originalFeedback ⊆ resource gTwo (pKeepTwo p).val := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hr
  rw [ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem original_feedback_then_service (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (diff : parity p ≠ parity q) :
    let x := target p q
    let w := Word.cons originalFeedback (Word.cons originalFeedback (pKeepTwo p).val.2)
    (InClass C gTwo (feedbackStep x) ≠ InClass C gTwo x) ∧
    InClass C gTwo (feedbackStep (feedbackStep x)) = InClass C gTwo x ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    ¬ RecordedArrival.paidArrival C p x := by
  dsimp only
  let x := target p q
  have back := feedback_return C x
  have bill : resource gTwo ⟨gTwo,Word.cons originalFeedback (Word.cons originalFeedback (pKeepTwo p).val.2)⟩ =
      resource gTwo (pKeepTwo p).val := by
    change keptFrag gTwo _ _ originalFeedback ∪ (keptFrag gTwo _ _ originalFeedback ∪ resource gTwo (pKeepTwo p).val) = _
    rw [Finset.union_eq_right.mpr (feedback_bill_subset p),Finset.union_eq_right.mpr (feedback_bill_subset p)]
  refine ⟨back.1,back.2,⟨⟨ServingMotion.finish (feedbackStep (feedbackStep x)),
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,?_⟩,?_⟩,bill,RecordedArrival.two_site_does_not_arrive C hC p q diff⟩
  · exact (ServingMotion.executes_iff p _ _).mpr ⟨decide_eq_true rfl,rfl⟩
  · exact (congrArg (calibration gTwo) bill).le.trans (ServingMotion.admitted_from_start C hC p Finset.univ).2

/-- Once service has drawn both listed places, the original feedback can move with
every listed side still drawn at its intermediate step. -/
theorem service_holds_both_through_feedback (x : St gTwo) (i : Fin (twoModulators.dims.1+1)) :
    (dMarksTwo i).val (feedbackStep (ServingMotion.finish x)) = true := by
  change (value ((feedbackStep (ServingMotion.finish x)).2.1 i) || _) = true
  rw [feedback_keeps_own,finish_own]
  rfl

#print axioms feedback_return
#print axioms original_feedback_then_service
#print axioms service_holds_both_through_feedback


/-- A second control chooses the actual state the original service itself has just
produced from the two-site state. It carries the same complete task and the same grid. -/
noncomputable def maintainedAlignment (C : NNReal) (hr : Respects C) (p q : V3) : Retarget.Align C hr gTwo where
  carrier := APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (target p q))
  carried := (alignTwo C hr p).carried
  active := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with hd | hd
    · subst d
      exact decide_eq_true rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
      exact ServingMotion.finish_side _ i

/-- At the control occupant the unmodified full server itself returns to its exact
carrier. Both modulator sides stay marked during the genuine modulator feedback,
the intermediate carrier physically differs and the second feedback returns. -/
theorem maintained_two_site_without_formation (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (diff : parity p ≠ parity q) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := maintainedAlignment C hr p q
    let x := ServingMotion.finish (target p q)
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧ pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    APFB01.physicalClass (InClass C gTwo) x = a.carrier ∧
    InClass C gTwo x (pKeepTwo p).val ∧
    (∃ y, Executes step (pKeepTwo p).val.2 x y ∧ InClass C gTwo y = InClass C gTwo x) ∧
    (∀ i, (dMarksTwo i).val (feedbackStep x) = true) ∧
    InClass C gTwo (feedbackStep x) ≠ InClass C gTwo x ∧
    InClass C gTwo (feedbackStep (feedbackStep x)) = InClass C gTwo x ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 ∧
    ¬ RecordedArrival.paidArrival C p x := by
  dsimp only
  let x := ServingMotion.finish (target p q)
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
  obtain ⟨base,joint,_,_,cost⟩ := Retarget.field_transfer_from_pass223 C hC p (field p q)
  have active := Retarget.transfer C hr gTwo (Retarget.alignment C hr p (field p q))
    (maintainedAlignment C hr p q) rfl base
  have returns := (original_service_returns_iff C p x (decide_eq_true rfl)).mpr (finish_own (target p q))
  have feedback := feedback_return C x
  have run := (ServingMotion.executes_iff p x (ServingMotion.finish x)).mpr ⟨decide_eq_true rfl,rfl⟩
  refine ⟨active,joint,rfl,⟨⟨_,run⟩,(ServingMotion.admitted_from_start C hC p Finset.univ).2⟩,
    returns,service_holds_both_through_feedback _,feedback.1,feedback.2,cost,?_⟩
  intro arrival
  obtain ⟨a,b⟩ := target_accepts_both C hC p q diff
  have lift (j : V3) (seen : InClass C gTwo (target p q) (probe j)) : InClass C gTwo x (probe j) :=
    (probe_iff C hC j x).mpr ((probe_iff C hC j (target p q)).mp seen)
  exact diff (FormationSelection.formation_restricts_affordable_probes C hC p x arrival p q (lift _ a) (lift _ b))

#print axioms maintained_two_site_without_formation

end APFOne.ReturnTest