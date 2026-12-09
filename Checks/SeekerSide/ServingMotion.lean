import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
open APFMark.Inside (twoModulators)

namespace APFOne.ServingMotion

/-- The pair is already tied at the same original grid state.
    The two listed marks start on the sides chosen by H. -/
noncomputable def start (p0 : V3) (H : Finset (Fin (twoModulators.dims.1 + 1))) : St gTwo :=
  (APFPaper6.TiedGrid.occ p0, APFMark.Inside.stateOf twoModulators H)

/-- The actual output of the marks fragment of the full serving word. -/
def finish (x : St gTwo) : St gTwo :=
  (x.1, APFMark.Inside.runWire twoModulators.dims
    (APFMark.Inside.prWire twoModulators.dims (APFMark.Inside.marksAt twoModulators Finset.univ)) x.2)

/-- Complete execution of the original pKeepTwo, with no appended fragment. -/
theorem executes_iff (p0 : V3) (x y : St gTwo) :
    Executes step (pKeepTwo p0).val.2 x y ↔
      x.1.1 (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) = true ∧ y = finish x := by
  constructor
  · rintro ⟨m, ⟨hg, hm⟩, n, ⟨_, hn⟩, he⟩
    change m = x at hm
    subst m
    change n = finish x at hn
    change n = y at he
    exact ⟨hg, he.symm.trans hn⟩
  · rintro ⟨hg, rfl⟩
    exact ⟨x, ⟨hg, rfl⟩, finish x, ⟨True.intro, rfl⟩, rfl⟩

theorem executes_from_start (p0 : V3) (H : Finset (Fin (twoModulators.dims.1 + 1))) :
    Executes step (pKeepTwo p0).val.2 (start p0 H) (finish (start p0 H)) :=
  (executes_iff _ _ _).2 ⟨decide_eq_true rfl, rfl⟩

theorem start_side (p0 : V3) (H : Finset (Fin (twoModulators.dims.1 + 1)))
    (i : Fin (twoModulators.dims.1 + 1)) :
    (dMarksTwo i).val (start p0 H) = decide (i ∈ H) :=
  Classical.choose_spec (twoModulators.free (fun j => decide (j ∈ H))) i

theorem finish_side (x : St gTwo) (i : Fin (twoModulators.dims.1 + 1)) :
    (dMarksTwo i).val (finish x) = true := by
  have hm : APFMark.Inside.marksAt twoModulators Finset.univ i = LawsOfForm.marked := by
    simp [APFMark.Inside.marksAt, APFMark.Listed.marksAt]
  change (LawsOfForm.value (APFMark.Inside.drawCell twoModulators.dims x.2
    (.beside (LawsOfForm.embed (APFMark.Inside.marksAt twoModulators Finset.univ i)) (.var i.val))) || _) = true
  rw [hm]
  rfl

/-- The very same complete protocol flips both original listed readings on this raw input.
    The input and output keep the grid component fixed. -/
theorem both_sides_change (p0 : V3) :
    Executes step (pKeepTwo p0).val.2 (start p0 ∅) (finish (start p0 ∅)) ∧
    (finish (start p0 ∅)).1 = (start p0 ∅).1 ∧
    ∀ i, (dMarksTwo i).val (start p0 ∅) = false ∧ (dMarksTwo i).val (finish (start p0 ∅)) = true := by
  refine ⟨executes_from_start _ _, rfl, fun i => ⟨?_, finish_side _ _⟩⟩
  simp [start_side]

/-- At the named occupant the same full word runs, and both listed sides start and finish true. -/
theorem named_occupant_sides (p0 : V3) :
    Executes step (pKeepTwo p0).val.2 (occTwo p0) (finish (occTwo p0)) ∧
    ∀ i, (dMarksTwo i).val (occTwo p0) = true ∧ (dMarksTwo i).val (finish (occTwo p0)) = true := by
  refine ⟨executes_from_start _ Finset.univ, fun i => ⟨?_, finish_side _ _⟩⟩
  change (dMarksTwo i).val (start p0 Finset.univ) = true
  simp [start_side]

/-- The two ends are separated even after passing to physical continuation classes. -/
theorem ends_physically_distinct (C : NNReal) (hr : Respects C) (p0 : V3) :
    InClass C gTwo (start p0 ∅) ≠ InClass C gTwo (finish (start p0 ∅)) := by
  intro h
  have heq := hr gTwo (dMarksTwo 0) _ _ h
  obtain ⟨_, _, hf⟩ := both_sides_change p0
  rw [(hf 0).1, (hf 0).2] at heq
  contradiction

/-- Both listed places are kept by the wire because the same original raw input witnesses
    that each side can change. -/
theorem marks_records (p0 : V3) :
    APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (APFMark.Inside.prWire twoModulators.dims
        (APFMark.Inside.marksAt twoModulators Finset.univ))) = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, rfl, i.isLt, (start p0 ∅).2, ?_⟩
  obtain ⟨_, _, hf⟩ := both_sides_change p0
  change (dMarksTwo i).val (finish (start p0 ∅)) ≠ (dMarksTwo i).val (start p0 ∅)
  rw [(hf i).1, (hf i).2]
  decide

/-- The bill of the unchanged word counts one grid pair record and the original two marks records. -/
theorem original_records (p0 : V3) :
    resource gTwo (pKeepTwo p0).val =
      ({APFPaper6.TiedGrid.pairRec (0, 0) p0 false} : Finset APFPaper6.TiedGrid.Rc).map (inlE gTwo) ∪
      (Finset.univ : Finset (Fin (twoModulators.dims.1 + 1))).map (inrE gTwo) := by
  change _ ∪ ((APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (APFMark.Inside.prWire twoModulators.dims
        (APFMark.Inside.marksAt twoModulators Finset.univ)))).map (inrE gTwo) ∪ ∅) = _
  rw [Finset.union_empty, marks_records p0]
  rfl

theorem exact_bill (p0 : V3) : calibration gTwo (resource gTwo (pKeepTwo p0).val) = 3 := by
  rw [original_records]
  unfold calibration
  have hd : Disjoint
      (({APFPaper6.TiedGrid.pairRec (0, 0) p0 false} : Finset APFPaper6.TiedGrid.Rc).map (inlE gTwo))
      ((Finset.univ : Finset (Fin (twoModulators.dims.1 + 1))).map (inrE gTwo)) := by
    apply Finset.disjoint_left.mpr
    intro r hl hr
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨k, _, h⟩ := Finset.mem_map.mp hr
    cases h
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin]
  change ((1 + (1 + 1) : ℕ) : NNReal) = 3
  norm_num

/-- Replacing the raw start does not affect the complete word or its account. -/
theorem admitted_from_start (C : NNReal) (hC : 1 ≤ C) (p0 : V3)
    (H : Finset (Fin (twoModulators.dims.1 + 1))) :
    InClass C gTwo (start p0 H) (pKeepTwo p0).val := by
  refine ⟨⟨_, executes_from_start _ _⟩, ?_⟩
  rw [exact_bill]
  change 3 ≤ C + ((1 + 1 : ℕ) : NNReal)
  calc
    (3 : NNReal) = 1 + ((1 + 1 : ℕ) : NNReal) := by norm_num
    _ ≤ _ := add_le_add_left hC _


/-- Keeping the original joint task requires the pair record and each listed place's record. -/
theorem in_full_joint (C : NNReal) (hr : Respects C) (p0 : V3) :
    pKeepTwo p0 ∈ APFB06.extensionalJoint (maint gTwo)
      (fun p s t => suff gTwo p s (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t))
      (fun p t s => uses gTwo p (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t) s)
      (alignTwo C hr p0).carried := by
  intro t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  refine ⟨maint gTwo _, fun _ h => h, ?_, trivial⟩
  change suff gTwo (pKeepTwo p0) (maint gTwo (pKeepTwo p0))
    ((APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo))
      ((APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo)).symm d))
  rw [Equiv.apply_symm_apply]
  rcases Finset.mem_insert.mp hd with hd | hd
  · subst d
    refine ⟨Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false), ?_,
      Or.inl ⟨Sum.inr (p0, false), rfl, rfl⟩⟩
    change _ ∈ resource gTwo (pKeepTwo p0).val
    rw [original_records]
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨Sum.inr i, ?_, Or.inr ⟨i, rfl, rfl⟩⟩
    change _ ∈ resource gTwo (pKeepTwo p0).val
    rw [original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)


/-- For any input representing the actual named carrier, every original distinction has
    the same reading at the two ends of this exact serving word. -/
theorem carrier_preserves_all_distinctions (C : NNReal) (hr : Respects C) (p0 : V3)
    (x y : St gTwo) (hx : InClass C gTwo x = InClass C gTwo (occTwo p0))
    (he : Executes step (pKeepTwo p0).val.2 x y) (D : Dist gTwo) : D.val x = D.val y := by
  obtain ⟨_, rfl⟩ := (executes_iff p0 x y).mp he
  rcases D with ⟨f, ⟨d, rfl⟩ | ⟨i, rfl⟩⟩
  · rfl
  · change (dMarksTwo i).val x = (dMarksTwo i).val (finish x)
    exact (hr gTwo (dMarksTwo i) x (occTwo p0) hx).trans
      (((named_occupant_sides p0).2 i).1.trans (finish_side x i).symm)

/-- The alternate raw witness is necessarily outside the named occupant's carrier. -/
theorem start_distinct_from_named_carrier (C : NNReal) (hr : Respects C) (p0 : V3) :
    InClass C gTwo (start p0 ∅) ≠ InClass C gTwo (occTwo p0) := by
  intro h
  have heq := hr gTwo (dMarksTwo 0) _ _ h
  rw [((both_sides_change p0).2.2 0).1, ((named_occupant_sides p0).2 0).1] at heq
  contradiction


/-- The first place's own-cell reading supplies a common continuation test for the two ends.
    The test has an empty ledger and is not appended to the serving word. -/
def readFirst : WordFrom Fr gTwo :=
  ⟨gTwo, Word.single (Fr.marks (0, 0) (APFMark.Words.Fr.read twoModulators 0))⟩

theorem readFirst_iff (C : NNReal) (x : St gTwo) :
    InClass C gTwo x readFirst ↔ LawsOfForm.value (x.2.1 0) = true := by
  constructor
  · rintro ⟨⟨y, m, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro hr
    refine ⟨⟨x, x, ⟨hr, rfl⟩, rfl⟩, ?_⟩
    have hzero : resource gTwo readFirst = ∅ := by
      change (∅ : Finset (Fin (twoModulators.dims.1 + 1))).map (inrE gTwo) ∪ ∅ = ∅
      simp
    rw [hzero]
    simp [calibration]

theorem first_own_cell_after (x : St gTwo) : LawsOfForm.value ((finish x).2.1 0) = true := by
  change LawsOfForm.value (APFMark.Inside.drawCell twoModulators.dims x.2
    (.beside (LawsOfForm.embed (APFMark.Inside.marksAt twoModulators Finset.univ 0)) (.var 0))) = true
  have hm : APFMark.Inside.marksAt twoModulators Finset.univ 0 = LawsOfForm.marked := by
    simp [APFMark.Inside.marksAt, APFMark.Listed.marksAt]
  rw [hm]
  rfl

/-- The own-cell test applies to any execution, including one whose initial place side is
    already true from the surrounding expression. It only requires that the own cell reads false. -/
theorem false_own_cell_separates (C : NNReal) (p0 : V3) (x y : St gTwo)
    (he : Executes step (pKeepTwo p0).val.2 x y) (hf : LawsOfForm.value (x.2.1 0) = false) :
    ¬ InClass C gTwo x readFirst ∧ InClass C gTwo y readFirst := by
  obtain ⟨_, rfl⟩ := (executes_iff p0 x y).mp he
  refine ⟨?_, (readFirst_iff C _).mpr (first_own_cell_after x)⟩
  intro h
  have heq := (readFirst_iff C _).mp h
  rw [hf] at heq
  contradiction


theorem direct_test_separates_ends (C : NNReal) (p0 : V3) :
    ¬ InClass C gTwo (start p0 ∅) readFirst ∧
    InClass C gTwo (finish (start p0 ∅)) readFirst := by
  constructor
  · intro h
    have hval := (readFirst_iff C _).mp h
    have hside := ((both_sides_change p0).2.2 0).1
    change (LawsOfForm.value ((start p0 ∅).2.1 0) || _) = false at hside
    rw [hval] at hside
    contradiction
  · exact (readFirst_iff C _).mpr (first_own_cell_after _)


#print axioms false_own_cell_separates
#print axioms direct_test_separates_ends
#print axioms carrier_preserves_all_distinctions
#print axioms start_distinct_from_named_carrier
#print axioms in_full_joint
#print axioms exact_bill
#print axioms admitted_from_start
#print axioms executes_iff
#print axioms both_sides_change
#print axioms named_occupant_sides
#print axioms ends_physically_distinct

end APFOne.ServingMotion

