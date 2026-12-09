import RouteSettings

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.MarkSelector

/-- Only the second listed cell is redrawn. All eighteen inner cells remain raw. -/
def wire (expr : LawsOfForm.Expr) : Wire twoModulators.dims :=
  (fun i => if i.val = 1 then expr else .var i.val, fun j => .var (2 + j.val))

def probe (want : Bool) : LawsOfForm.Expr :=
  if want then .var 15 else .cross (.var 15)

def redraw (expr : LawsOfForm.Expr) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (wire expr))
def read : Fr gTwo gTwo := .marks (0,0) (.read twoModulators 1)

def test (want : Bool) : Word Fr gTwo gTwo :=
  .cons (redraw (probe want)) (.cons read (.cons (redraw .blank) (.nil _)))

private theorem accepts_read (want actual : Bool) :
    APFMark.Words.runs (.read twoModulators 1)
      (runWire twoModulators.dims (wire (probe want)) (LoadedResult.ctrl actual).2) ↔ want = actual := by
  change LawsOfForm.value ((runWire twoModulators.dims (wire (probe want)) (LoadedResult.ctrl actual).2).1 1) = true ↔ _
  cases want <;> cases actual <;> decide +kernel

theorem restored (want actual : Bool) :
    runWire twoModulators.dims (wire .blank)
      (runWire twoModulators.dims (wire (probe want)) (LoadedResult.ctrl actual).2) =
        (LoadedResult.ctrl actual).2 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl

def exposed (want actual : Bool) : APFMark.Words.St twoModulators :=
  runWire twoModulators.dims (wire (probe want)) (LoadedResult.ctrl actual).2

/-- Both listed sides are initially blank in each of the two exact controls. -/
theorem original_sides (actual : Bool) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (LoadedResult.ctrl actual).2 = false := by
  fin_cases i <;> cases actual <;> rfl

/-- Both true readings have the same listed side pair (false,true). A wrong
test has (false,false). Every off-list cell, including the phase, is retained. -/
theorem exposure (want actual : Bool) :
    sideAt twoModulators.dims twoModulators.content 0 (exposed want actual) = false ∧
    sideAt twoModulators.dims twoModulators.content 1 (exposed want actual) = decide (want = actual) ∧
    (exposed want actual).2 = (LoadedResult.ctrl actual).2.2 := by
  refine ⟨?_,?_,?_⟩
  · cases want <;> cases actual <;> rfl
  · cases want <;> cases actual <;> rfl
  · funext j
    fin_cases j <;> rfl

/-- Each displayed step has exactly the same grid and record book. The
middle step runs exactly in the matching case. -/
theorem grid_throughout (want actual : Bool) (grid : TiedGrid.St) :
    step gTwo gTwo (redraw (probe want)) (grid,(LoadedResult.ctrl actual).2) (grid,exposed want actual) ∧
    (step gTwo gTwo read (grid,exposed want actual) (grid,exposed want actual) ↔ want = actual) ∧
    step gTwo gTwo (redraw .blank) (grid,exposed want actual) (grid,(LoadedResult.ctrl actual).2) := by
  refine ⟨⟨trivial,rfl⟩,⟨fun ran => (accepts_read want actual).mp ran.1,
    fun same => ⟨(accepts_read want actual).mpr same,rfl⟩⟩,
    ⟨trivial,Prod.ext rfl (restored want actual).symm⟩⟩

/-- A successful guard restores the complete input, book, field and raw marks.
A mismatched guard has no endpoint. -/
theorem outcome (want actual : Bool) (grid : TiedGrid.St) (y : St gTwo) :
    Executes step (test want) (grid,(LoadedResult.ctrl actual).2) y ↔
      want = actual ∧ y = (grid,(LoadedResult.ctrl actual).2) := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,_,⟨_,rfl⟩,last⟩
    exact ⟨(accepts_read want actual).mp yes,last.symm.trans (Prod.ext rfl (restored want actual))⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(accepts_read _ _).mpr rfl,rfl⟩,_,⟨trivial,rfl⟩,Prod.ext rfl (restored _ _)⟩

theorem accepts_iff (want actual : Bool) (grid : TiedGrid.St) :
    Executes step (test want) (grid,(LoadedResult.ctrl actual).2) (grid,(LoadedResult.ctrl actual).2) ↔
      want = actual := by rw [outcome]; simp

private theorem limited (expr : LawsOfForm.Expr) :
    keptFrag gTwo gTwo gTwo (redraw expr) ⊆ {Sum.inr 1} := by
  classical
  intro r hr
  change r ∈ Finset.map (inrE gTwo) _ at hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hr
  fin_cases i
  · obtain ⟨_,_,z,ne⟩ := (Finset.mem_filter.mp hi).2
    exact (ne rfl).elim
  · exact Finset.mem_singleton_self _

private theorem positive (want : Bool) :
    Sum.inr 1 ∈ keptFrag gTwo gTwo gTwo (redraw (probe want)) := by
  classical
  apply Finset.mem_map.mpr
  refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,by decide, (LoadedResult.ctrl want).2,?_⟩,rfl⟩
  cases want <;> decide +kernel

/-- The probe and reset share the second modulator's single listed address. -/
theorem price (want : Bool) : charge (test want) = {Sum.inr 1} := by
  have freeRead : keptFrag gTwo gTwo gTwo read = ∅ := by
    change Finset.map (inrE gTwo) ∅ = ∅
    rw [Finset.map_empty]
  change keptFrag _ _ _ (redraw (probe want)) ∪ (keptFrag _ _ _ read ∪ (keptFrag _ _ _ (redraw .blank) ∪ ∅)) = _
  rw [freeRead,Finset.empty_union,Finset.union_empty]
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (limited _) (limited _)
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (positive want))

theorem paid (want : Bool) :
    charge (test want) ∪ resource gTwo (pKeepTwo site).val = resource gTwo (pKeepTwo site).val := by
  rw [price,Finset.union_eq_right,Finset.singleton_subset_iff,ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩)

/-- A branch's actual route can follow only its matching test. The suffix
starts in the identical raw state that entered the corresponding test. -/
theorem guard_suffix {h : Ctx} (want actual : Bool) (grid : TiedGrid.St)
    (w : Word Fr gTwo h) (y : St h) :
    Executes step ((test want).append w) (grid,(LoadedResult.ctrl actual).2) y ↔
      want = actual ∧ Executes step w (grid,(LoadedResult.ctrl actual).2) y := by
  rw [executes_append]
  constructor
  · rintro ⟨m,first,tail⟩
    obtain ⟨matchBit,rfl⟩ := (outcome want actual grid m).mp first
    exact ⟨matchBit,tail⟩
  · rintro ⟨rfl,tail⟩
    exact ⟨_,(accepts_iff _ _ grid).mpr rfl,tail⟩

#print axioms grid_throughout
#print axioms exposure
#print axioms outcome
#print axioms price
#print axioms paid
#print axioms guard_suffix
end APFOne.MarkSelector
