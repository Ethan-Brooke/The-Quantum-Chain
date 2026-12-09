import FamilyRepair

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside
open APFOne.OccupiedFlight

namespace APFOne.FreeRedraw

def fragment : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (secondRingWire secondCellIn))
def word : Word Fr gTwo gTwo := Word.single fragment

def after (x : St gTwo) : St gTwo :=
  (x.1,runWire twoModulators.dims (secondRingWire secondCellIn) x.2)

theorem executes (x : St gTwo) : Executes step word x (after x) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

/-- The internal redraw acts on the second ring, preserving the whole first
ring, the original grid, and the raw cell driving the second ring. -/
theorem parts (x : St gTwo) :
    secondOf (after x).2 = runWire modulator.dims (ringWireIn cellIn) (secondOf x.2) ∧
    firstOf (after x).2 = firstOf x.2 ∧ (after x).1 = x.1 ∧
    (after x).2.2 9 = x.2.2 9 := by
  have h := APFMark.Wired.a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first x.2
  exact ⟨h.1,h.2,rfl,rfl⟩

private theorem mark_side (z : APFMark.Inside.St twoModulators) (i : Fin (twoModulators.dims.1+1)) :
    sideAt _ twoModulators.content i (runWire _ (secondRingWire secondCellIn) z) =
      sideAt _ twoModulators.content i z := by fin_cases i <;> rfl

theorem all_declared (x : St gTwo) (d : Dist gTwo) : d.val (after x) = d.val x := by
  rcases d with ⟨_,⟨r,rfl⟩ | ⟨i,rfl⟩⟩
  · rfl
  · exact mark_side x.2 i

theorem empty_resource : resource gTwo ⟨gTwo,word⟩ = ∅ := by
  have noMarks : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators (secondRingWire secondCellIn)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i mem
    obtain ⟨z,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact changed (mark_side z i)
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators (secondRingWire secondCellIn))).map
    (inrE gTwo) ∪ ∅ = ∅
  rw [noMarks]
  simp

theorem admitted_everywhere (C : NNReal) (x : St gTwo) : InClass C gTwo x ⟨gTwo,word⟩ := by
  refine ⟨⟨_,executes x⟩,?_⟩
  rw [empty_resource]
  simp [calibration]

theorem unchanged_bill (p : V3) :
    resource gTwo ⟨gTwo,word.append (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val ∧
    resource gTwo ⟨gTwo,(pKeepTwo p).val.2.append word⟩ = resource gTwo (pKeepTwo p).val := by
  have unchanged (w : Word Fr gTwo gTwo) :
      charge (word.append w) = charge w ∧ charge (w.append word) = charge w := by
    have e : charge word = ∅ := empty_resource
    rw [charge_append,charge_append,e,Finset.empty_union,Finset.union_empty]
    exact ⟨rfl,rfl⟩
  exact unchanged (pKeepTwo p).val.2

#print axioms parts
#print axioms all_declared
#print axioms empty_resource
#print axioms admitted_everywhere
#print axioms unchanged_bill
end APFOne.FreeRedraw
