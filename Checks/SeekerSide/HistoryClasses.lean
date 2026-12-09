import MemoryConsumer
import GridFollower
import FieldContinuation

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.HistoryClasses

def bit (x : St gTwo) := LawsOfForm.value (x.2.2 13)
def assay : Word Fr gTwo gTwo := .cons MemoryConsumer.showBit (Word.single MarkSelector.read)

theorem assay_run (x y : St gTwo) :
    Executes step assay x y ↔ bit x = true ∧ y = act MemoryConsumer.showBit x := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,last⟩
    exact ⟨yes,last.symm⟩
  · rintro ⟨yes,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨yes,rfl⟩,rfl⟩

theorem assay_price : charge assay = {Sum.inr 1} := by
  classical
  have freeRead : keptFrag gTwo gTwo gTwo MarkSelector.read = ∅ := by
    change Finset.map (inrE gTwo) ∅ = ∅
    rw [Finset.map_empty]
  change keptFrag _ _ _ MemoryConsumer.showBit ∪ (keptFrag _ _ _ MarkSelector.read ∪ ∅) = _
  rw [freeRead,Finset.empty_union,Finset.union_empty]
  apply Finset.Subset.antisymm
  · intro r h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    fin_cases i
    · obtain ⟨_,_,z,ne⟩ := (Finset.mem_filter.mp hi).2
      exact (ne rfl).elim
    · exact Finset.mem_singleton_self _
  · apply Finset.singleton_subset_iff.mpr
    apply Finset.mem_map.mpr
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,by decide,(LoadedResult.ctrl true).2,?_⟩,rfl⟩
    decide +kernel

theorem assay_admitted (C : NNReal) (x : St gTwo) :
    InClass C gTwo x ⟨gTwo,assay⟩ ↔ bit x = true := by
  constructor
  · rintro ⟨⟨y,ran⟩,_⟩
    exact ((assay_run x y).mp ran).1
  · intro yes
    refine ⟨⟨_,(assay_run _ _).mpr ⟨yes,rfl⟩⟩,?_⟩
    change calibration gTwo (charge assay) ≤ cap C gTwo
    rw [assay_price]
    have one : calibration gTwo ({(inrE gTwo) 1} : Finset (Rec gTwo)) = 1 := by
      unfold calibration
      rw [Finset.card_singleton,Nat.cast_one]
    apply le_trans one.le
    change (1 : NNReal) ≤ C + 2
    exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left (show 0 ≤ C by positivity))

private theorem identical_test {C : NNReal} {x y : St gTwo}
    (same : APFB01.physicalClass (InClass C gTwo) x = APFB01.physicalClass (InClass C gTwo) y)
    (w : Word Fr gTwo gTwo) :
    InClass C gTwo x ⟨gTwo,w⟩ = InClass C gTwo y ⟨gTwo,w⟩ := by
  let desc : APFB01.PhysicalState (InClass C gTwo) → Prop := Quot.lift
    (fun z => InClass C gTwo z ⟨gTwo,w⟩) (fun _ _ eq => congrFun eq _)
  exact congrArg desc same

theorem bit_of_class {C : NNReal} {x y : St gTwo}
    (same : APFB01.physicalClass (InClass C gTwo) x = APFB01.physicalClass (InClass C gTwo) y) :
    bit x = bit y := by
  have test := identical_test same assay
  have iffBit := (assay_admitted C x).symm.trans ((Iff.of_eq test).trans (assay_admitted C y))
  cases hx : bit x <;> cases hy : bit y <;> simp_all

private theorem nonzero_scale (r : Bool) : LoadedResult.scale r ≠ (0,0) := by
  cases r <;> decide +kernel

private theorem scaled_classes (C : NNReal) (base : Bool → St gTwo)
    (remembers : ∀ a, bit (base a) = a) (r a s b : Bool) :
    APFB01.physicalClass (InClass C gTwo) (CornerScalar.state (LoadedResult.scale r) (base a)) =
      APFB01.physicalClass (InClass C gTwo) (CornerScalar.state (LoadedResult.scale s) (base b)) ↔ a = b := by
  rw [CornerScalar.physical C _ (nonzero_scale r),CornerScalar.physical C _ (nonzero_scale s)]
  constructor
  · intro same
    exact (remembers a).symm.trans ((bit_of_class same).trans (remembers b))
  · rintro rfl
    rfl

/-- Four concrete writer cuts yield exactly two physical classes. -/
theorem cut_classes (C : NNReal) (r a s b : Bool) :
    APFB01.physicalClass (InClass C gTwo) (RouteService.cut r a) =
      APFB01.physicalClass (InClass C gTwo) (RouteService.cut s b) ↔ a = b := by
  exact scaled_classes C LoadedResult.target (fun a => by cases a <;> rfl) r a s b

/-- Four literal named finishes yield the same partition by original mark setting. -/
theorem finish_classes (C : NNReal) (r a s b : Bool) :
    APFB01.physicalClass (InClass C gTwo) (MemoryConsumer.arrive r a) =
      APFB01.physicalClass (InClass C gTwo) (MemoryConsumer.arrive s b) ↔ a = b := by
  exact scaled_classes C (fun a => ServingMotion.finish (LoadedResult.target a))
    (fun a => by cases a <;> rfl) r a s b

private def freshBase (a : Bool) := act GridFollower.makeSide (ServingMotion.finish (LoadedResult.target a))

private theorem fresh_scaled (r a : Bool) :
    GridFollower.after r a = CornerScalar.state (LoadedResult.scale r) (freshBase a) :=
  FieldContinuation.terminal_scaled (LoadedResult.scale r) (Word.single GridFollower.makeSide)
    (ServingMotion.finish (LoadedResult.target a))

/-- The later writer really adds a way record. The route scalar still
disappears from the continuation class and the stored mark still separates it. -/
theorem after_grid_classes (C : NNReal) (r a s b : Bool) :
    APFB01.physicalClass (InClass C gTwo) (GridFollower.after r a) =
      APFB01.physicalClass (InClass C gTwo) (GridFollower.after s b) ↔ a = b := by
  rw [fresh_scaled r a,fresh_scaled s b]
  exact scaled_classes C freshBase (fun a => by cases a <;> rfl) r a s b

/-- A separate zero-address native read (of register 0) never confuses the
writer boundary with the completed keeper, including across different trials. -/
theorem cut_ne_finish (C : NNReal) (r a s b : Bool) :
    APFB01.physicalClass (InClass C gTwo) (RouteService.cut r a) ≠
      APFB01.physicalClass (InClass C gTwo) (MemoryConsumer.arrive s b) := by
  intro same
  let w : Word Fr gTwo gTwo := Word.single MemoryConsumer.latch
  have lit : runs MemoryConsumer.latch (MemoryConsumer.arrive s b) := by
    change LawsOfForm.value ((MemoryConsumer.display (RouteService.cut s b).1 b).2.1 0) = true
    have lit := (MemoryConsumer.registered (RouteService.cut s b).1 b).2.1
    change (LawsOfForm.value ((MemoryConsumer.display (RouteService.cut s b).1 b).2.1 0) || false) = true at lit
    simpa only [Bool.or_false] using lit
  have paid : InClass C gTwo (MemoryConsumer.arrive s b) ⟨gTwo,w⟩ := by
    refine ⟨⟨_,_,⟨lit,rfl⟩,rfl⟩,?_⟩
    have e : resource gTwo ⟨gTwo,w⟩ = ∅ := by
      change Finset.map (inrE gTwo) ∅ ∪ ∅ = ∅
      simp
    rw [e]
    simp [calibration]
  obtain ⟨⟨_,_,⟨impossible,_⟩,_⟩,_⟩ := (identical_test same w).mpr paid
  exact Bool.false_ne_true impossible

#print axioms assay_admitted
#print axioms bit_of_class
#print axioms cut_classes
#print axioms finish_classes
#print axioms after_grid_classes
#print axioms cut_ne_finish
end APFOne.HistoryClasses
