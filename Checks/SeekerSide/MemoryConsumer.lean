import PortService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.MemoryConsumer

def kept (a : Bool) := (ServingMotion.finish (LoadedResult.ctrl a)).2
def arrive (r a : Bool) := ServingMotion.finish (RouteService.cut r a)

/-- The same straight exposure at register 1 on every trial. -/
def showBit : Fr gTwo gTwo := MarkSelector.redraw (MarkSelector.probe true)
def latch : Fr gTwo gTwo := .marks (0,0) (.read twoModulators 0)

/-- The keeper's listed cell was precisely the marked row beside the original
blank. Redraw that original syntax, retaining all hidden cells. -/
def keeperExpr : LawsOfForm.Expr :=
  .beside (LawsOfForm.embed (marksAt twoModulators Finset.univ 1)) .blank

def restore : Fr gTwo gTwo := MarkSelector.redraw keeperExpr
def word : Word Fr gTwo gTwo := .cons showBit (.cons latch (.cons restore (.nil _)))

def display (grid : TiedGrid.St) (a : Bool) := act showBit (grid,kept a)

theorem named_finish (r a : Bool) : arrive r a = ((RouteService.cut r a).1,kept a) := rfl

theorem hidden_survives (a : Bool) : (kept a).2 = (LoadedResult.ctrl a).2.2 := by
  funext j
  fin_cases j <;> rfl

theorem registered (grid : TiedGrid.St) (a : Bool) :
    (display grid a).1 = grid ∧ (dMarksTwo 0).val (display grid a) = true ∧
    (dMarksTwo 1).val (display grid a) = a ∧ (display grid a).2.2 = (LoadedResult.ctrl a).2.2 := by
  refine ⟨rfl,?_,?_,?_⟩
  · exact ServingMotion.finish_side (LoadedResult.ctrl a) 0
  · cases a <;> rfl
  · funext j
    fin_cases j <;> rfl

private theorem ready (grid : TiedGrid.St) (a : Bool) : runs latch (display grid a) := by
  have lit := (registered grid a).2.1
  change (LawsOfForm.value ((display grid a).2.1 0) || false) = true at lit
  change LawsOfForm.value ((display grid a).2.1 0) = true
  simpa only [Bool.or_false] using lit

private theorem restores (grid : TiedGrid.St) (a : Bool) :
    act restore (display grid a) = (grid,kept a) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · funext i
    fin_cases i
    · rfl
    · rfl
  · funext j
    fin_cases j <;> rfl

/-- Actual common write, actual common native read, and literal restoration.
The native read at register 0 accepts both while register 1 carries the bit. -/
theorem trace (grid : TiedGrid.St) (a : Bool) :
    step gTwo gTwo showBit (grid,kept a) (display grid a) ∧
    step gTwo gTwo latch (display grid a) (display grid a) ∧
    step gTwo gTwo restore (display grid a) (grid,kept a) :=
  ⟨⟨trivial,rfl⟩,⟨ready grid a,rfl⟩,⟨trivial,(restores grid a).symm⟩⟩

theorem run (grid : TiedGrid.St) (a : Bool) :
    Executes step word (grid,kept a) (grid,kept a) := by
  obtain ⟨s,l,r⟩ := trace grid a
  exact ⟨_,s,_,l,_,r,rfl⟩

/-- One independent native test at register 1 discriminates the displayed
settings. It is a continuation available at the display and is not appended. -/
theorem diagnostic (grid : TiedGrid.St) (a : Bool) :
    Executes step (Word.single MarkSelector.read) (display grid a) (display grid a) ↔ a = true := by
  have bit : runs MarkSelector.read (display grid a) ↔ a = true := by
    change LawsOfForm.value ((LoadedResult.ctrl a).2.2 13) = true ↔ _
    cases a <;> decide +kernel
  constructor
  · rintro ⟨_,h,_⟩
    exact bit.mp h.1
  · intro h
    exact ⟨_,⟨bit.mpr h,rfl⟩,rfl⟩

private theorem admission_read (C : NNReal) (grid : TiedGrid.St) (a : Bool) :
    InClass C gTwo (display grid a) ⟨gTwo,Word.single MarkSelector.read⟩ ↔ a = true := by
  constructor
  · rintro ⟨⟨_,_,⟨yes,_⟩,_⟩,_⟩
    have bit : LawsOfForm.value ((LoadedResult.ctrl a).2.2 13) = a := by cases a <;> rfl
    exact bit.symm.trans yes
  · intro yes
    refine ⟨⟨_,(diagnostic grid a).mpr yes⟩,?_⟩
    have empty : resource gTwo ⟨gTwo,Word.single MarkSelector.read⟩ = ∅ := by
      change (Finset.map (inrE gTwo) ∅) ∪ ∅ = ∅
      simp
    rw [empty]
    simp [calibration]

theorem display_classes (C : NNReal) (g h : TiedGrid.St) :
    APFB01.physicalClass (InClass C gTwo) (display g false) ≠
      APFB01.physicalClass (InClass C gTwo) (display h true) := by
  intro eq
  let admits : APFB01.PhysicalState (InClass C gTwo) → Prop := Quot.lift
    (fun x => InClass C gTwo x ⟨gTwo,Word.single MarkSelector.read⟩)
    (fun _ _ same => congrFun same _)
  have same : InClass C gTwo (display g false) ⟨gTwo,Word.single MarkSelector.read⟩ =
      InClass C gTwo (display h true) ⟨gTwo,Word.single MarkSelector.read⟩ := congrArg admits eq
  have impossible := (admission_read C g false).mp (same.mpr ((admission_read C h true).mpr rfl))
  cases impossible

/-- The route may vary at any fixed mark, or the entire incoming grid may be
replaced at fixed marks. Both observations depend only on this surviving bit. -/
theorem crossed (g h : TiedGrid.St) (a b : Bool) :
    (dMarksTwo 1).val (display g a) = (dMarksTwo 1).val (display h b) ↔ a = b := by
  rw [(registered g a).2.2.1,(registered h b).2.2.1]

private theorem limited (expr : LawsOfForm.Expr) :
    keptFrag gTwo gTwo gTwo (MarkSelector.redraw expr) ⊆ {Sum.inr 1} := by
  classical
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hr
  fin_cases i
  · obtain ⟨_,_,z,ne⟩ := (Finset.mem_filter.mp hi).2
    exact (ne rfl).elim
  · exact Finset.mem_singleton_self _

theorem price : charge word = {Sum.inr 1} := by
  classical
  have freeLatch : keptFrag gTwo gTwo gTwo latch = ∅ := by
    change Finset.map (inrE gTwo) ∅ = ∅
    rw [Finset.map_empty]
  have active : Sum.inr 1 ∈ keptFrag gTwo gTwo gTwo showBit := by
    apply Finset.mem_map.mpr
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,by decide,(LoadedResult.ctrl true).2,?_⟩,rfl⟩
    decide +kernel
  change keptFrag _ _ _ showBit ∪ (keptFrag _ _ _ latch ∪ (keptFrag _ _ _ restore ∪ ∅)) = _
  rw [freeLatch,Finset.empty_union,Finset.union_empty]
  exact Finset.Subset.antisymm (Finset.union_subset (limited _) (limited _))
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ active))

def whole (a r : Bool) := (PortService.history a a r).append word

theorem whole_bill (a r : Bool) :
    resource gTwo ⟨gTwo,whole a r⟩ = resource gTwo (pKeepTwo site).val := by
  change charge ((PortService.history a a r).append word) = _
  rw [charge_append,price]
  have previous : charge (PortService.history a a r) = resource gTwo (pKeepTwo site).val := PortService.billed a a r
  rw [previous,Finset.union_eq_left,Finset.singleton_subset_iff,ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨1,Finset.mem_univ _,rfl⟩)

theorem all_runs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a r : Bool) :
    let start := RouteService.start GeometricService.source
    let finish := arrive r a
    let y := display (RouteService.cut r a).1 a
    Executes step (PortService.history a a r) start finish ∧
    step gTwo gTwo showBit finish y ∧ step gTwo gTwo latch y y ∧ step gTwo gTwo restore y finish ∧
    (dMarksTwo 1).val y = a ∧
    Executes step (whole a r) start finish ∧ InClass C gTwo start ⟨gTwo,whole a r⟩ ∧
    FirstPairRecord.fullProtocol site ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ task ∈ (alignTwo C hr site).carried, task.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    resource gTwo ⟨gTwo,whole a r⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,whole a r⟩) = 3 := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,member,tasks,early,_,_,_⟩ := PortService.full_service C hc hr a r
  obtain ⟨s,l,re⟩ := trace (RouteService.cut r a).1 a
  have actual : Executes step (whole a r) (RouteService.start GeometricService.source) (arrive r a) :=
    (executes_append step _ _ _ _).mpr ⟨_,early,run _ _⟩
  have bill := whole_bill a r
  have cost := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨early,s,l,re,(registered _ a).2.2.1,actual,⟨⟨_,actual⟩,bill ▸ cost⟩,
    member,tasks,bill,bill ▸ ServingMotion.exact_bill site⟩

#print axioms registered
#print axioms diagnostic
#print axioms crossed
#print axioms trace
#print axioms whole_bill
#print axioms all_runs
end APFOne.MemoryConsumer
